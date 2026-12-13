import TeachingOrders.Count

/-!
# Colored Hamming lines

A line of color `a` varies the coordinate indexed by `a`. Distinct points
on the same line carry the very same copy in both directions. Two active
blocks either specify a line through the center, or leave at most two
possible centers.
-/

open Finset
open scoped Classical
open TeachingOrders (tally tally_sum)

namespace MutualTests

structure Params where
  B : ℕ
  two_le : 2 ≤ B

theorem Params.pos (σ : Params) : 0 < σ.B := Nat.lt_of_lt_of_le (by decide : 0 < 2) σ.two_le

instance (σ : Params) : NeZero σ.B := ⟨σ.pos.ne'⟩

variable {A : Type*} {B : ℕ}

/-- Two points in the same line, allowing equality. -/
def Line (a : A) (v w : A → Fin B) : Prop := ∀ i, i ≠ a → v i = w i

variable {a b : A} {v w x y : A → Fin B}

theorem Line.symm (h : Line a v w) : Line a w v := fun i hi => (h i hi).symm

theorem Line.trans (h : Line a v w) (h' : Line a w x) : Line a v x :=
  fun i hi => (h i hi).trans (h' i hi)

theorem Line.unique (h : Line a v w) (h' : Line b v w) (hne : v ≠ w) : a = b := by
  by_contra hab
  apply hne
  funext i
  by_cases hi : i = a
  · exact h' i (hi ▸ hab)
  · exact h i hi

/-- Data, a copy in the specified color, or an inactive block. -/
noncomputable def role (v w : A → Fin B) : Option (Option A) :=
  if w = v then some none
  else if h : ∃ a, Line a v w then some (some h.choose) else none

@[simp] theorem role_self (v : A → Fin B) : role v v = some none := by simp [role]

theorem role_eq_some_none : role v w = some none ↔ w = v := by
  unfold role
  split_ifs <;> simp_all

theorem role_of_line (h : Line a v w) (hne : v ≠ w) : role v w = some (some a) := by
  have he : ∃ i, Line i v w := ⟨a, h⟩
  rw [role, if_neg hne.symm, dif_pos he, he.choose_spec.unique h hne]

theorem line_of_active (h : role v w ≠ none) (hne : v ≠ w) : ∃ a, Line a v w := by
  by_contra hn
  exact h (by rw [role, if_neg hne.symm, dif_neg hn])

theorem Line.active (h : Line a v w) : role v w ≠ none := by
  by_cases hne : v = w
  · simp [hne]
  · simp [role_of_line h hne]

/-- Points on different lines through a vertex are not adjacent. -/
theorem role_none_of_fork (hx : Line a v x) (hy : Line b v y)
    (hxv : v ≠ x) (hyv : v ≠ y) (hab : a ≠ b) : role x y = none := by
  have hxy : x ≠ y := by
    rintro rfl
    exact hab (hx.unique hy hxv)
  by_contra hn
  obtain ⟨c, hc⟩ := line_of_active hn hxy
  have hca : c = a := by
    by_contra hne
    apply hxv
    funext i
    by_cases hi : i = a
    · subst i
      exact (hy a hab).trans (hc a (Ne.symm hne)).symm
    · exact hx i hi
  subst c
  exact hab ((hx.trans hc).unique hy hyv)

/-- Every common closed neighbor of two adjacent vertices lies on their line. -/
theorem line_of_common (hxy : Line a x y) (hne : x ≠ y)
    (hx : role x v ≠ none) (hy : role y v ≠ none) : Line a x v := by
  by_cases he : x = v
  · exact fun i _ => congrFun he i
  obtain ⟨b, hb⟩ := line_of_active hx he
  by_cases hab : a = b
  · exact hab ▸ hb
  · exact absurd (role_none_of_fork hxy hb hne he hab) hy

variable [DecidableEq A]

/-- When the endpoints differ in two coordinates, the third anchor's block
chooses which endpoint supplies the first differing coordinate. -/
noncomputable def midpoint (x y z : A → Fin B) : A → Fin B :=
  if h : ∃ i, x i ≠ y i then
    if z = y then Function.update y h.choose (x h.choose)
    else Function.update x h.choose (y h.choose)
  else x

theorem exists_midpoint (hx : role v x ≠ none) (hy : role v y ≠ none)
    (hxy : role x y = none) :
    midpoint x y x = v ∨ midpoint x y y = v := by
  have hne : x ≠ y := by rintro rfl; simp at hxy
  have hvx : v ≠ x := by rintro rfl; exact hy hxy
  have hvy : v ≠ y := by
    rintro rfl
    obtain ⟨a, ha⟩ := line_of_active hx hvx
    exact ha.symm.active hxy
  obtain ⟨a, ha⟩ := line_of_active hx hvx
  obtain ⟨b, hb⟩ := line_of_active hy hvy
  have hab : a ≠ b := by
    rintro rfl
    exact (ha.symm.trans hb).active hxy
  have hd : ∃ i, x i ≠ y i := Function.ne_iff.mp hne
  rw [midpoint, midpoint, dif_pos hd, dif_pos hd, if_neg hne, if_pos rfl]
  by_cases he : hd.choose = a
  · left
    rw [he]
    funext i
    by_cases hi : i = a
    · subst i; rw [Function.update_self, hb a hab]
    · rw [Function.update_of_ne hi, ha i hi]
  · have he' : hd.choose = b := by
      by_contra hn
      exact hd.choose_spec ((ha _ he).symm.trans (hb _ hn))
    right
    rw [he']
    funext i
    by_cases hi : i = b
    · subst i; rw [Function.update_self, ha b hab.symm]
    · rw [Function.update_of_ne hi, hb i hi]


omit [DecidableEq A] in
theorem active_symm (h : role v w ≠ none) : role w v ≠ none := by
  by_cases hne : v = w
  · simp [hne]
  obtain ⟨i, hi⟩ := line_of_active h hne
  exact hi.symm.active

theorem exists_neighbor (σ : Params) (v : A → Fin σ.B) (a : A) :
    ∃ w, v ≠ w ∧ Line a v w := by
  let z : Fin σ.B := ⟨0, σ.pos⟩
  let u : Fin σ.B := ⟨1, σ.two_le⟩
  have hzu : z ≠ u := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  obtain ⟨t, ht⟩ : ∃ t, v a ≠ t := by
    by_cases hz : v a = z
    · exact ⟨u, hz ▸ hzu⟩
    · exact ⟨z, hz⟩
  refine ⟨Function.update v a t, ?_, fun i hi => (Function.update_of_ne hi _ _).symm⟩
  intro he
  exact ht ((congrFun he a).trans (Function.update_self _ _ _))

/-- A set of exactly `t+1` selected vertices, joined in both directions. -/
def Clique {V : Type*} (t : ℕ) (R : V → V → Prop) (P : V → Prop) : Prop :=
  ∃ S : Finset V, #S = t + 1 ∧ (∀ x ∈ S, P x) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R x y

theorem Clique.map {V W : Type*} {t : ℕ} {R : V → V → Prop} {P : V → Prop}
    {R' : W → W → Prop} {P' : W → Prop} (ht : Clique t R P) (f : V → W)
    (hf : Function.Injective f) (hp : ∀ x, P x → P' (f x))
    (hr : ∀ x y, P x → P y → R x y → R' (f x) (f y)) : Clique t R' P' := by
  obtain ⟨S, hS, hP, hR⟩ := ht
  refine ⟨S.image f, (card_image_of_injective S hf).trans hS, ?_, ?_⟩
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
    exact hp x (hP x hx)
  · intro w hw u hu hne
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
    exact hr x y (hP x hx) (hP y hy) (hR x hx y hy (ne_of_apply_ne f hne))

theorem clique_of_large {V : Type*} [Fintype V] {t : ℕ} {R : V → V → Prop} {P : V → Prop}
    (h : t < tally P) (hall : ∀ x y, P x → P y → x ≠ y → R x y) : Clique t R P := by
  obtain ⟨S, hs, hc⟩ := exists_subset_card_eq h
  have hp : ∀ x ∈ S, P x := fun x hx => (mem_filter.1 (hs hx)).2
  exact ⟨S, hc, hp, fun x hx y hy => hall x y (hp x hx) (hp y hy)⟩

variable [Fintype A]

/-- Every color class is a union of disjoint cliques of size `B`. -/
theorem role_clique (σ : Params) (a : A) (P : (A → Fin σ.B) → Prop) {t : ℕ}
    (hP : t * Fintype.card (A → Fin σ.B) < σ.B * tally P) :
    Clique t (fun v w => role w v = some (some a)) P := by
  let d (z : Fin σ.B) (i : A) := if i = a then z else 0
  let f (v : A → Fin σ.B) (z : Fin σ.B) := v + d z
  have total : ∑ v, tally (fun z => P (f v z)) = σ.B * tally P := by
    simp only [tally_sum]
    rw [sum_comm]
    calc
      _ = ∑ _ : Fin σ.B, ∑ v, if P v then 1 else 0 := by
        refine sum_congr rfl fun z _ => ?_
        exact Equiv.sum_comp (Equiv.addRight (d z)) (fun v => if P v then 1 else 0)
      _ = _ := by rw [sum_const, card_univ, smul_eq_mul, Fintype.card_fin]
  obtain ⟨v, hv⟩ : ∃ v, t < tally (fun z => P (f v z)) := by
    by_contra! h
    have := sum_le_sum (s := univ) fun v _ => h v
    rw [total, sum_const, card_univ, smul_eq_mul, mul_comm _ t] at this
    exact hP.not_ge this
  have hi : Function.Injective (f v) := by
    intro z z' he
    simpa [f, d] using congrFun he a
  have ht := clique_of_large (R := fun z z' => z ≠ z') hv (fun _ _ _ _ h => h)
  exact ht.map (f v) hi (fun _ h => h) (fun z z' _ _ h =>
    role_of_line (fun i hii => by simp [f, d, hii]) (hi.ne h.symm))

end MutualTests
