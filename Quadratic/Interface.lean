import NearQuadraticTeaching.Record
import OrdinaryRecords.Packet

/-!
# Record rules for named locations

The name of a location is read from the bottom up. Access to the first
`h` entries suffices to decide acceptance through height `h`. The path
oracle is required only on queries already separated by their names.
-/

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic

abbrev Name (k : ℕ) (F : Type) := Fin k → F × F

variable {k m : ℕ} {F : Type}

def Agree (h : ℕ) (s t : Name k F) := ∀ i : Fin k, i.val < h → s i = t i

structure Rule (k m : ℕ) (F : Type) where
  accept : Name k F → Rec k m → Prop
  small : ∀ s w, Rec.par w = Rec.emp → accept s w
  trunc : ∀ s w, accept s w → ∀ t, accept s (Rec.truncLt t w)
  localize : ∀ s t w, Agree (Rec.ht w - 1) s t → (accept s w ↔ accept t w)
  extend : ∀ h < k, ∀ S : Finset (Name k F × Rec k m),
    (∀ x ∈ S, accept x.1 x.2 ∧ x.2 ≠ Rec.emp ∧ Rec.ht x.2 ≤ h) →
    (∀ a : ℕ, #(S.filter fun x => h+1 - Rec.ht x.2 ≤ a) ≤ a) →
    ∃ g : Fin m, ∀ x ∈ S, accept x.1 (Rec.snoc x.2 h g)

namespace Rule

variable (R : Rule k m F)

def answer (P : Rec k m) (s : Name k F) (w : Rec k m) :=
  (∀ i : Fin k, i.val + 1 = Rec.ht w → P i = none) ∧ R.accept s (Rec.merge (Rec.ht w) w P)

def Short (A : ℕ) :=
  ∀ (I : Type) [Fintype I] (s : I → Name k F) (w : I → Rec k m),
    (∀ i j, Agree (max (Rec.ht (w i)) (Rec.ht (w j))) (s i) (s j) → i = j) →
    ShortRecords.Packet (fun (P : Rec k m) i => decide (R.answer P (s i) (w i))) A A

end Rule

abbrev depth (n : ℕ) := (n^2)^2
abbrev copies (n : ℕ) := (depth n)^10

def RulesGoal : Prop :=
  ∃ A : ℕ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 2^((depth n)^2) →
    ∃ R : Rule (depth n) (copies n) F, R.Short (A * n^2)

end Quadratic

end
