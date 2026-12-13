import Quadratic.Encode.Immediate
import Quadratic.Encode.Delayed

open Finset Filter NQT ShortRecords ShortRecords.Sample
open scoped Classical

noncomputable section

namespace Quadratic.Encode

variable {q m n M L a B C : ℕ} {F K X I : Type} [Zero F] [Field K] [Fintype K]
    [NeZero q] [NeZero m] [NeZero M] [NeZero L] [Fintype I]
    (D : Domain X I) (P : X → Word q m) (s : I → Tags q F) (w : I → Word q m)
    {A : Tests n q m L M F K} (R : Word q m)

def responseCost (B a q : ℕ) :=
  join (join q q) (join (immediateCost B q) (2*a*q))

theorem responses (hm : M ≤ q) (hb : 0 < B) (hd : A.D.Good L M B C)
    (ho : OffsetBound A.D L M a) (hg : GoodTest A.D A.poly)
    (hr : ∀ x S, D x S → profile (P x) = profile R) :
    Code D (Predict fun x i => decide (w i ≠ Rec.emp ∧ A.raw (s i) (w i) (P x)))
      (responseCost B a q) := by
  have ht := (later_code D P w).pair (near_code D P w)
  have hc := (immediate_code D P w s hb hd).pair (delayed_code D P s w R hm ho hg hr)
  apply (ht.pair hc).predict
  intro y x S z U i hx hy hz hu hi hj
  apply decide_eq_decide.mpr
  apply and_congr_right
  intro hw
  exact Tests.raw_iff hw ((hr x S hx).trans (hr z U hz).symm)
    (decide_eq_decide.mp ((hy.1.1 i hi).symm.trans (hu.1.1 i hj)))
    (decide_eq_decide.mp ((hy.1.2 i hi).symm.trans (hu.1.2 i hj)))
    (decide_eq_decide.mp ((hy.2.1 i hi).symm.trans (hu.2.1 i hj)))
    (fun h₁ h₂ => (hy.2.2 i hi hw h₁).trans (hu.2.2 i hj hw h₂).symm)

end Quadratic.Encode

end
