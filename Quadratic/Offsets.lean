import Quadratic.Masks

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic

variable {K : Type} {q k m L : ℕ}

def ahead (T : Finset (Fin q)) (b c : Fin q) := #(T.filter fun j => b < j ∧ j < c)

/-- The unknown letter is in slot e of its batch. Count forward through
the strictly later multiple blocks to find checks by the next batch. -/
def OffsetHit (D : Masks q k m K) (T : Finset (Fin q)) (g : Fin q → Fin m)
    (b : Fin q) (e : Fin L) (x : K) :=
  ∃ c ∈ T, b < c ∧ L ≤ e.val + 1 + ahead T b c ∧ e.val + 1 + ahead T b c < 2*L ∧
    D.hit c (g c) x

def OffsetsGoal : Prop :=
  ∀ B C : ℕ, 0 < B → ∃ A : ℕ, ∀ {q k m L M : ℕ} {K : Type} [Field K] [Fintype K]
    (D : Masks q k m K), D.Good L M B C →
    ∀ (T : Finset (Fin q)), #T ≤ M → ∀ g : Fin q → Fin m,
    ∀ (J : Finset (Fin q)), #J ≤ M →
    ∀ (I : Type) [Fintype I] (b : I → Fin q) (e : I → Fin L) (f : I → K × K),
    ShortRecords.Packet (fun (x : Fin q → Letter k m) i =>
      decide (b i ∈ J ∧ OffsetHit D T g (b i) (e i) (affine (f i) (D.code (b i) (x (b i))))))
      (A*M) (A*M)

end Quadratic

end
