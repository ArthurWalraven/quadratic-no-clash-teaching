import Quadratic.Interface
import ShortRecords.Table.Rectangle

/-!
# The finite masks needed by the record rule

All three checks at a given block may use the same forbidden set. The
density bound is stated after taking a product over all the anchors.
-/

open Finset Filter
open scoped Classical

noncomputable section

namespace Quadratic

abbrev Letter (k m : ℕ) := Fin k × Fin m
abbrev bits (n : ℕ) := Nat.clog 2 (depth n)
abbrev batch (n : ℕ) := (bits n)^2
abbrev width (n : ℕ) := (bits n)^3
abbrev anchors (q : ℕ) := 32768 * q

structure Masks (q k m : ℕ) (K : Type) where
  hit : Fin q → Fin m → K → Prop
  code : Fin q → Letter k m ↪ K

variable {q k m : ℕ} {K : Type}

def affine [Field K] (f : K × K) (x : K) := f.1*x + f.2

namespace Masks

variable (D : Masks q k m K)

def blocked (T : Finset (Fin q)) (g : Fin q → Fin m) (x : K) :=
  ∃ b ∈ T, D.hit b (g b) x

def allowed [Fintype K] (T : Finset (Fin q)) (g : Fin q → Fin m) :=
  univ.filter fun x => ¬ D.blocked T g x

def candidates [Field K] (T : Finset (Fin q)) (g : Fin q → Fin m)
    (b : Fin q) (H : Finset (K × K)) :=
  univ.filter fun x : Letter k m => ∀ f ∈ H, D.blocked T g (affine f (D.code b x))

structure Good [Field K] [Fintype K] (L M B C : ℕ) : Prop where
  quota : ∀ (b : Fin q) (S : Finset K), #S ≤ 3*q →
    ∃ g : Fin m, ∀ x ∈ S, ¬ D.hit b g x
  density : ∀ T : Finset (Fin q), (#T = 1 ∨ #T = L) → ∀ g : Fin q → Fin m,
    (#(D.allowed T g))^(anchors q) * k^(256 * #T) ≤ (Fintype.card K)^(anchors q)
  rectangle : ∀ b : Fin q, ¬ ShortRecords.Table.Rectangle B (D.hit b)
  sparse : ∀ T : Finset (Fin q), #T ≤ M → ∀ g : Fin q → Fin m,
    ∀ J : Finset (Fin q), #J ≤ M → ∀ H : Fin q → Finset (K × K),
    (∀ i ∈ J, #(H i) = B ∧ ∀ f ∈ H i, f.1 ≠ 0) →
    ∑ i ∈ J, #(D.candidates T g i (H i)) ≤ C*M

end Masks

def MasksGoal : Prop :=
  ∃ B C : ℕ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), Fintype.card K ≤ (depth n)^61 ∧
    ∃ D : Masks (n^2) (depth n) (copies n) K, D.Good (batch n) (width n) B C

end Quadratic

end
