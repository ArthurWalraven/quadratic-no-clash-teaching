import Quadratic.Law.Reduction
import OrdinaryRecords.Parallel
import Quadratic.Survival.Room

open Finset Filter NQT ShortRecords ShortRecords.Sample
open scoped Classical

noncomputable section

namespace Quadratic.Encode

variable {q k m n M L a : ℕ} {F K X I : Type} [Field K]

def OffsetBound (D : Masks q k m K) (L M a : ℕ) :=
  ∀ (T : Finset (Fin q)), #T ≤ M → ∀ g : Fin q → Fin m,
    ∀ (J : Finset (Fin q)), #J ≤ M →
    ∀ (I : Type) [Fintype I] (b : I → Fin q) (e : I → Fin L) (f : I → K × K),
    Packet (fun (x : Fin q → Letter k m) i =>
      decide (b i ∈ J ∧ OffsetHit D T g (b i) (e i) (affine (f i) (D.code (b i) (x (b i))))))
      (a*M) (a*M)

variable [Zero F] [NeZero q] [NeZero m] [NeZero M] [NeZero L] [Fintype K] [Fintype I]
    (D : Domain X I) (P : X → Word q m) (s : I → Tags q F) (w : I → Word q m)
    {A : Tests n q m L M F K} (R : Word q m)

/-- The probe for a query has to be decoded only in histories in which
the query can depend on the unknown singleton. -/
theorem delayed_code (hm : M ≤ q) (ho : OffsetBound A.D L M a)
    (hg : GoodTest A.D A.poly) (hr : ∀ x S, D x S → profile (P x) = profile R) :
    Code D (fun x S (y : I → Bool) => ∀ i ∈ S, w i ≠ Rec.emp → live (w i) (P x) →
      (A.delayed (s i) (follow (w i) (P x)) (home (w i)) ↔ y i = true)) (2*a*q) := by
  choose e f hf using fun i => Tests.probe hg (s i) R (w i)
  let b := fun i => home (w i)
  have hc := Code.all D (fun i => winId M (b i)) _
    (fun x _ => lastData (P x))
    (fun o => ho (multiples M o.val R) (multiples_size _ _) (version R)
      (blocks M o.val q) (blocks_size _) I b e f)
  rw [Fintype.card_fin] at hc
  refine (hc.weaken ?_).relax ?_
  · calc
      _ = a * (countWin q M * M) := by ring
      _ ≤ a * (2*q) := Nat.mul_le_mul_left _ (window_bound _ _ hm)
      _ = _ := by ring
  intro x S hx y hy i hi hw hl
  rw [hy i hi,decide_eq_true_eq]
  exact (hf i _ (hr x S hx) hw hl).trans (and_iff_right (mem_blocks.mpr rfl)).symm

end Quadratic.Encode

end
