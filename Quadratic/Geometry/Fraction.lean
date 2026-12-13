import Quadratic.Geometry.Transfer

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic

open MutualTests (NonClashing StableOnFull)

/-- At most one short row per tag and orbit. Both inequalities are
cleared of denominators, including that of the uniform mean. -/
def Fraction {n : ℕ} (C : Finset (Finset (Fin n))) (k : ℕ)
    (T : C → Finset (Fin n)) : Prop :=
  #{x | #(T x) < k + 1} * 2^(k^2) ≤ #C * (k * k^10 + 1) ∧
  #C * (k+1) * (2^(k^2) - (k * k^10 + 1)) ≤
    (∑ x, #(T x)) * 2^(k^2)

def FractionGoal : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∃ (n k : ℕ) (Y : Finset (Finset (Fin n))),
      c * (d : ℝ)^2 ≤ (↑(k+1 : ℕ) : ℝ) ∧ (↑(k+1 : ℕ) : ℝ) ≤ C * (d : ℝ)^2 ∧
      Bounds Y d (k+1) ∧
      (∀ T : Y → Finset (Fin n), NonClashing T → Fraction Y k T) ∧
      (∀ (T : Y → Finset (Fin n)) (out : Finset (Fin n) → Finset (Fin n) → Finset (Fin n)),
        StableOnFull T out → Fraction Y k T)

variable {k m : ℕ} {F X Y Z : Type} [Field F] {f : X → Y → Prop}

def Mobile (f : X → Y → Prop) (k m : ℕ) (F : Type) [Field F] :=
  ∃ A : Turns k m F X, ∀ x S, #S < k + 1 → ∃ t,
    ∀ z, Match f (A.go t x z) x S

theorem Mobile.copy [Fintype Y] (h : Mobile f k m F) (d : ℕ) :
    Mobile (Copies.bit d f) k m F := by
  obtain ⟨A,ha⟩ := h
  let B : Turns k m F (Owner d × X) :=
    { go := fun t x z => (x.1,A.go t x.2 z)
      zero := fun _ _ => Prod.ext rfl (A.zero _ _)
      add := fun _ _ _ _ => Prod.ext rfl (A.add ..)
      inj := fun _ _ _ _ he => A.inj _ _ (Prod.mk.inj he).2 }
  refine ⟨B,?_⟩
  rintro ⟨a,x⟩ S hs
  obtain ⟨t,ht⟩ := ha x _ ((Copies.block_card a S).trans_lt hs)
  exact ⟨t,fun z => Copies.agree (ht z)⟩

theorem Turns.tagged (A : Turns k m F X) {I : Type} (x : I → X) (t : I → Move k m)
    (hx : ∀ i j z w, A.go (t i) (x i) z = x j → A.go (t j) (x j) w = x i → i = j) :
    Function.Injective (fun p : I × F => (t p.1,A.go (t p.1) (x p.1) p.2)) := by
  rintro ⟨i,z⟩ ⟨j,w⟩ he
  obtain ⟨ht,hh⟩ := Prod.mk.inj he
  have he : i = j := hx i j (z-w) (w-z)
    (A.orbit (by rwa [← ht] at hh)) (A.orbit (by rw [ht] at hh;exact hh.symm))
  subst j
  exact Prod.ext rfl (A.inj _ _ hh)

variable [Fintype F] [Fintype X] [Fintype Y] [DecidableEq Y] [DecidableEq Z]

def relabeled (f : X → Y → Prop) (e : Y ≃ Z) (x : X) : NQT.relabel e (family f) :=
  ⟨(row f x).map e.toEmbedding,map_mem_relabel.mpr (row_mem _ _)⟩

omit [DecidableEq Z] in
theorem relabeled_surjective (f : X → Y → Prop) (e : Y ≃ Z) :
    Function.Surjective (relabeled f e) := by
  intro u
  obtain ⟨v,hv,he⟩ := exists_of_mem_relabel u.property
  obtain ⟨x,rfl⟩ := mem_family.mp hv
  exact ⟨x,Subtype.ext he⟩

omit [DecidableEq Z] in
theorem relabeled_injective {r : ℕ} (h : Sharp f r) (e : Y ≃ Z) :
    Function.Injective (relabeled f e) := by
  intro x y he
  exact h.injective (map_inj.mp (congrArg Subtype.val he))

theorem Match.back {x y : X} {U : Finset Z} (e : Y ≃ Z)
    (h : Match f x y (U.map e.symm.toEmbedding)) :
    (relabeled f e x).val ∩ U = (relabeled f e y).val ∩ U := by
  have he := congrArg (Finset.map e.toEmbedding) h.inter
  rw [map_inter,map_inter,map_symm_map] at he
  exact he

theorem Mobile.count (h : Mobile f k m F) (hs : Sharp f (k+1)) (e : Y ≃ Z)
    (T : NQT.relabel e (family f) → Finset Z) (ht : NonClashing T) :
    #{x | #(T x) < k+1} * Fintype.card F ≤ #(NQT.relabel e (family f)) * (k*m+1) := by
  obtain ⟨A,ha⟩ := h
  let C := NQT.relabel e (family f)
  let S := univ.filter (fun x : C => #(T x) < k+1)
  choose x hx using fun i : S => relabeled_surjective f e i.val
  choose t hfree using fun i : S => ha (x i) ((T i.val).map e.symm.toEmbedding)
    (by rw [card_map];exact (mem_filter.mp i.property).2)
  have he (i j : S) (z : F) (he : A.go (t i) (x i) z = x j) :
      j.val.val ∩ T i.val = i.val.val ∩ T i.val := by
    have hu := Match.back e (hfree i z)
    rwa [he,hx j,hx i] at hu
  have hinj := A.tagged x t (by
    intro i j z w hij hji
    apply Subtype.ext
    by_contra hn
    apply ht _ _ hn
    rw [inter_union_distrib_left,inter_union_distrib_left,he i j z hij,he j i w hji])
  have hc := Fintype.card_le_of_injective _ hinj
  have hf : Fintype.card X ≤ #C := by
    simpa [C] using Fintype.card_le_of_injective _ (relabeled_injective hs e)
  unfold Move at hc
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_option,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,mul_comm (k*m+1)] at hc
  exact hc.trans (Nat.mul_le_mul_right _ hf)

end Quadratic

end
