import Quadratic.Geometry.Stage

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic

open Quadratic.Hamming

variable {k m h : ℕ} {F X : Type} {R : Rule k m F} {s t : Name k F} {w z P Q : Rec k m}

def Available (h : ℕ) (tag : Move k m) :=
  ∀ (i : Fin k) (g : Fin m), tag = some (i,g) → i.val < h

def atLevel (h : ℕ) (tag : Move k m) : Option (Fin m) :=
  tag.bind fun p => if p.1.val = h then some p.2 else none

theorem Available.skip {tag : Move k m} (ht : Available h tag) : atLevel h tag = none := by
  cases tag with
  | none => rfl
  | some p => exact if_neg (ht p.1 p.2 rfl).ne

theorem Available.lift {tag : Move k m} (ht : Available h tag) : Available (h+1) tag :=
  fun i g e => Nat.lt_succ_of_lt (ht i g e)

structure Turns (k m : ℕ) (F X : Type) [Field F] where
  go : Move k m → X → F → X
  zero : ∀ t r, go t r 0 = r
  add : ∀ t r i j, go t (go t r i) j = go t r (i+j)
  inj : ∀ t r, Function.Injective (go t r)

variable [Field F] (A : Turns k m F X)

namespace Turns

def base (k m : ℕ) (F : Type) [Field F] : Turns k m F F where
  go _ u i := u+i
  zero _ _ := add_zero _
  add _ _ _ _ := add_assoc _ _ _
  inj _ _ := fun _ _ h => add_left_cancel h

def advance (h : ℕ) (tag : Move k m) (r : Lift X m F) (z : F) :=
  match atLevel h tag with
  | some g => (shift (r.2,g) r.1 z,r.2)
  | none => (r.1,A.go tag r.2 z)

def bump (h : ℕ) : Turns k m F (Lift X m F) where
  go := A.advance h
  zero := by
    rintro tag ⟨v,r⟩
    unfold advance
    cases atLevel h tag <;> simp [A.zero]
  add := by
    rintro tag ⟨v,r⟩ i j
    unfold advance
    cases atLevel h tag <;> simp [A.add]
  inj := by
    rintro tag ⟨v,r⟩ i j h
    unfold advance at h
    cases he : atLevel _ tag with
    | none =>
      rw [he] at h
      exact A.inj _ _ (Prod.mk.inj h).2
    | some g =>
      rw [he] at h
      exact shift_injective _ _ (Prod.mk.inj h).1

theorem lower {t : Move k m} (ht : Available h t) (v : Child X m F) (r : X) (z : F) :
    (A.bump h).go t (v,r) z = (v,A.go t r z) := by
  simp [bump,advance,ht.skip]

theorem top (hh : h < k) (g : Fin m) (v : Child X m F) (r : X) (z : F) :
    (A.bump h).go (some (⟨h,hh⟩,g)) (v,r) z = (shift (r,g) v z,r) := by
  simp [bump,advance,atLevel]

theorem orbit {t : Move k m} {r s : X} {i j : F} (he : A.go t r i = A.go t s j) :
    A.go t r (i-j) = s := by
  rw [sub_eq_add_neg,← A.add,he,A.add,add_neg_cancel,A.zero]

include A in
theorem nontrivial [Nonempty X] : Nontrivial X := by
  let r := Classical.arbitrary X
  exact ⟨A.go none r 0,A.go none r 1,fun h => zero_ne_one (A.inj _ _ h)⟩

end Turns

end Quadratic

end
