import Quadratic.OffsetProof.Letters

/-!
# Recovering all answers from the retained sites and the letter choices
-/

open Finset ShortRecords.Sample
open scoped Classical

noncomputable section

namespace Quadratic.OffsetProof.Problem

variable {q k m L B C M : ℕ} {I K : Type} [Field K] [Fintype K]
variable (Q : Problem q k m L I K)

def Boundaries (A : Finset I) (x : Letters q k m) (S U : Finset I) :=
  ∀ i ∈ S, Q.key i ∈ A.image Q.key → (¬Q.hit x i ↔ Enclosed Q.key Q.offset U i)

theorem boundary_code (B M : ℕ) (A : Finset I) :
    Code (Refine (fun _ _ => True) (Q.Report B M) A)
      (Q.Boundaries A) (2 * (B*M)) := by
  apply Code.subset
  intro x S h
  obtain ⟨U,hu,hc,he⟩ := extremes Q.key Q.offset (fun i => ¬Q.hit x i)
    (Q.miss_convex x) A S
  exact ⟨U,hu,hc.trans (Nat.mul_le_mul_left _ h.2.1),he⟩

theorem agree {x y : Letters q k m} {A S R U : Finset I}
    (hx : Q.Report B M x S A) (hy : Q.Report B M y R A)
    (he : Q.names B A x = Q.names B A y)
    (bx : Q.Boundaries A x S U) (by' : Q.Boundaries A y R U)
    {i : I} (hi : i ∈ S) (hi' : i ∈ R) : Q.answer x i = Q.answer y i := by
  apply decide_eq_decide.mpr
  refine and_congr_right fun hj => ?_
  by_cases hf : (Q.f i).1 = 0
  · exact Q.same_hit (.inr hf)
  by_cases hb : #(Q.read A (Q.b i)) = B
  · exact Q.same_hit (.inl (Q.letter_eq he hj hb))
  by_cases hn : Q.key i ∈ A.image Q.key
  · exact not_iff_not.mp ((bx _ hi hn).trans (by' _ hi' hn).symm)
  exact iff_of_false (fun h => hn (Q.named hx hi hj hf hb h))
    (fun h => hn (Q.named hy hi' hj hf hb h))

theorem code (hD : Q.Sparse B C M) (hj : #Q.J ≤ M) :
    Code (fun _ _ => True) (Predict Q.answer) ((21*B + 9*C)*M) := by
  have hc : Code (fun _ _ => True) (Predict Q.answer)
      (join (B*M) (join (C*M) (2*(B*M)))) := by
    refine (Q.report_code B hj).bind ?_
    intro A
    have hh := (Q.letter_code hD A).pair (Q.boundary_code B M A)
    refine hh.predict Q.answer ?_
    intro V x S y R i hx he hy hf hi hi'
    exact Q.agree hx.2 hy.2 (he.1.symm.trans hf.1) he.2 hf.2 hi hi'
  exact hc.weaken (by unfold join; exact le_of_eq (by ring))

end Quadratic.OffsetProof.Problem

end
