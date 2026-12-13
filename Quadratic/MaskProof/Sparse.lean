import Quadratic.MaskProof.Specs

/-!
# Translating the sampled witnesses to the aggregate bound
-/

open Finset
open scoped Classical

noncomputable section

namespace Quadratic.MaskProof

variable {X Y K : Type} {q k m B s M : ℕ}

def tagged [DecidableEq X] [DecidableEq Y] (J : Finset X) (F : X → Finset Y) :=
  J.biUnion fun i => (F i).image fun y => (i,y)

theorem mem_tagged [DecidableEq X] [DecidableEq Y] {J : Finset X} {F : X → Finset Y}
    {p : X × Y} : p ∈ tagged J F ↔ p.1 ∈ J ∧ p.2 ∈ F p.1 := by
  rcases p with ⟨i,y⟩
  simp [tagged]

theorem card_tagged [DecidableEq X] [DecidableEq Y] (J : Finset X) (F : X → Finset Y) :
    #(tagged J F) = ∑ i ∈ J, #(F i) := by
  unfold tagged
  rw [card_biUnion]
  · exact sum_congr rfl fun _ _ => card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro z hz h'z
  obtain ⟨_,_,rfl⟩ := mem_image.mp hz
  obtain ⟨_,_,h⟩ := mem_image.mp h'z
  exact hij (Prod.mk.inj h.symm).1

def make (w : Draw q k m K) (ha : Function.Injective w.1) : Masks q k m K where
  hit b g x := ¬ ShortRecords.Table.vote q (w.2 x b g)
  code b := ⟨fun x => w.1 (b,x), fun _ _ h => (Prod.mk.inj (ha h)).2⟩

def versions (T : Finset (Fin q)) (g : Fin q → Fin m) :=
  T.image fun i => (i,g i)

theorem blocked_iff {w : Draw q k m K} {ha : Function.Injective w.1}
    {T : Finset (Fin q)} {g : Fin q → Fin m} {x : K} :
    (make w ha).blocked T g x ↔ forbidden (versions T g) (w.2 x) := by
  simp [Masks.blocked, make, forbidden, versions]

variable [Field K] [Fintype K]

theorem sparse {w : Draw q k m K} (ha : Function.Injective w.1) (hs : ¬SparseFail B M s w)
    (T : Finset (Fin q)) (ht : #T ≤ M) (g : Fin q → Fin m)
    (J : Finset (Fin q)) (hj : #J ≤ M) (H : Fin q → Finset (K × K))
    (hH : ∀ i ∈ J, #(H i) = B ∧ ∀ f ∈ H i, f.1 ≠ 0) :
    ∑ i ∈ J, #((make w ha).candidates T g i (H i)) ≤ s := by
  let C := fun i => (make w ha).candidates T g i (H i)
  by_contra! h
  have hc : s ≤ #(tagged J C) := (card_tagged J C).symm ▸ h.le
  obtain ⟨S,sub,he⟩ := exists_subset_card_eq hc
  let E := tagged J H
  have hm : #E ≤ M * B := by
    rw [show E = tagged J H from rfl, card_tagged, sum_const_nat (m := B) (fun i hi => (hH i hi).1)]
    exact Nat.mul_le_mul_right _ hj
  have hh (i : Slot q k m) (hi : i ∈ S) : maps E i = H i.1 := by
    have := (mem_tagged.mp (sub hi)).1
    ext f
    simp [maps,E,mem_tagged,this]
  refine hs ⟨versions T g, card_image_le.trans ht, E, hm, S, he.le, he, ?_, ?_⟩
  · intro i hi
    rw [hh i hi]
    exact hH _ (mem_tagged.mp (sub hi)).1
  intro y hy
  obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hy
  rw [hh i hi] at hy
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
  have hci := (mem_tagged.mp (sub hi)).2
  simp only [C, Masks.candidates, mem_filter, mem_univ, true_and] at hci
  exact blocked_iff.mp (hci f hf)

end Quadratic.MaskProof

end
