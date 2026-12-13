import Quadratic.Geometry.Teaching
import Quadratic.Geometry.Deficit

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic

variable {X Y : Type}

def Match (f : X → Y → Prop) (x y : X) (U : Finset Y) :=
  ∀ i ∈ U, f x i ↔ f y i

theorem Match.symm {f : X → Y → Prop} {x y : X} {U : Finset Y} (h : Match f x y U) :
    Match f y x U := fun i hi => (h i hi).symm

structure Sharp (f : X → Y → Prop) (r : ℕ) : Prop where
  positive : ∀ x : X, ∃ U : Finset Y, #U = r ∧ (∀ i ∈ U, f x i) ∧
    ∀ y, (∀ i ∈ U, f y i) → y = x
  rival : ∀ x U, #U < r → ∃ y, y ≠ x ∧ Match f y x U
  clash : ∀ U : X → Finset Y, (∀ x, #(U x) < r) →
    ∃ x y, x ≠ y ∧ Match f x y (U x) ∧ Match f y x (U y)

variable {k m h : ℕ} {F : Type} [Field F] {R : Rule k m F}
  {d : Stage R h X} {A : Turns k m F X}

theorem Stage.Forcing.pick (ha : d.Forcing A) (r : X) (U : Finset X) (hu : #U < h+1) :
    ∃ t, d.Free A r U t := by
  obtain ⟨t,_,ht⟩ := ha r U (fun hf =>
    hu.not_ge ((hf _ le_rfl).trans (card_filter_le _ _)))
  exact ⟨t,ht⟩

theorem Stage.Forcing.rival (ha : d.Forcing A) (r : X) (U : Finset X) (hu : #U < h+1) :
    ∃ s, s ≠ r ∧ Match d.bit s r U := by
  obtain ⟨t,ht⟩ := ha.pick r U hu
  exact ⟨A.go t r 1,fun e => one_ne_zero (A.inj _ _ (e.trans (A.zero _ _).symm)),ht 1⟩

variable [Fintype F] [Fintype X] [Nonempty X]

theorem Turns.collision (A : Turns k m F X) (hl : k*m+1 < Fintype.card F)
    (t : X → Move k m) :
    ∃ r s, r ≠ s ∧ ∃ i j, A.go (t r) r i = s ∧ A.go (t s) s j = r := by
  let code := fun p : X × F => (t p.1,A.go (t p.1) p.1 p.2)
  have hc : Fintype.card (Move k m × X) < Fintype.card (X × F) := by
    unfold Move
    rw [Fintype.card_prod,Fintype.card_prod,mul_comm (Fintype.card X),
      Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_lt_mul_of_pos_right hl Fintype.card_pos
  obtain ⟨⟨r,i⟩,⟨s,j⟩,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt code hc
  change (t r,A.go (t r) r i) = (t s,A.go (t s) s j) at he
  obtain ⟨ht,hh⟩ := Prod.mk.inj he
  have hne : r ≠ s := by
    rintro rfl
    exact hn (Prod.ext rfl (A.inj _ _ hh))
  exact ⟨r,s,hne,i-j,j-i,A.orbit (by rwa [← ht] at hh),A.orbit (by rw [ht] at hh;exact hh.symm)⟩

theorem Stage.sharp (hp : d.Positive) (ha : d.Forcing A) (hl : k*m+1 < Fintype.card F) :
    Sharp d.bit (h+1) := by
  refine ⟨hp,ha.rival,?_⟩
  intro U hu
  choose t ht using fun x => ha.pick x (U x) (hu x)
  obtain ⟨r,s,hne,i,j,hi,hj⟩ := A.collision hl t
  exact ⟨r,s,hne,Match.symm (hi ▸ (show Match d.bit (A.go (t r) r i) r (U r) from ht r i)),
    Match.symm (hj ▸ (show Match d.bit (A.go (t s) s j) s (U s) from ht s j))⟩

end Quadratic

end
