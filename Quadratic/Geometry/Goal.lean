import GraphTeaching.Cube

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic

open GraphTeaching
open MutualTests (nctd binary StableOnFull)
open UnlabeledCompression (HasLabeledCompression HasUnlabeledCompression)

/-- All costs refer to a single finite class. The stable lower bound also
holds on full rows with a predictor on all intermediate restrictions. -/
structure Bounds {n : ℕ} (C : Finset (Finset (Fin n))) (d r : ℕ) : Prop where
  inhabited : C.Nonempty
  vc : C.vcDim = d
  noclash : nctd C = r
  minimum : t C = r
  recursive : rtd C = r
  maximum : td C = r
  positive : ∀ x ∈ C, teachingDim C x = r ∧ ∃ U ⊆ x, #U = r ∧ IsTeachingSet C x U
  stableSize : r ≤ Samples.ssc C
  stable : ∀ (tests : C → Finset (Fin n)) (out : Finset (Fin n) → Finset (Fin n) → Finset (Fin n)),
    StableOnFull tests out → ∃ x, r ≤ #(tests x)
  labeled : HasLabeledCompression (binary C) d 0
  unlabeled : HasUnlabeledCompression (binary C) d
  labeledLower : ∀ a b, HasLabeledCompression (binary C) a b → d ≤ 87 * (a + b)
  unlabeledLower : ∀ a, HasUnlabeledCompression (binary C) a → d ≤ a
  many : ∀ S W : Finset (Fin n), (extensions C S W).Nonempty →
    2 ^ (r - #S) ≤ #(extensions C S W)
  missing : ∀ S : Finset (Fin n), #S = d + 1 → ∃ W ⊆ S, extensions C S W = ∅

def Goal : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∃ (n r : ℕ) (Y : Finset (Finset (Fin n))),
      c * (d : ℝ)^2 ≤ r ∧ (r : ℝ) ≤ C * (d : ℝ)^2 ∧ Bounds Y d r

end Quadratic

end
