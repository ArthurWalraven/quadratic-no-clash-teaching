import Quadratic.Encode.Anchors
import Quadratic.Encode.Responses
import Quadratic.Law.Extension

open Finset NQT ShortRecords ShortRecords.Sample
open scoped Classical

noncomputable section

namespace Quadratic.Encode

variable {q m n M L a B C N u : ℕ} {F K I : Type} [Zero F] [Field K] [Fintype K]
    [NeZero q] [NeZero m] [NeZero M] [NeZero L] [NeZero n] [Fintype I]
    (s : I → Tags q F) (w : I → Word q m) {A : Tests n q m L M F K}

def cost (B a q : ℕ) :=
  join (anchors q) (join (1100*q) (responseCost B a q))

theorem cost_linear (B a q : ℕ) : cost B a q = cost B a 1 * q := by
  unfold cost anchors responseCost immediateCost Sample.join
  ring

theorem cost_pos (B a : ℕ) : 0 < cost B a 1 := by unfold cost anchors Sample.join; positivity

theorem encode (hs : Separated s w) (room : Room n q m N L M u K)
    (hb : 0 < B) (hd : A.D.Good L M B C) (ho : OffsetBound A.D L M a)
    (hp : Pressure A.D A.color N) (hg : GoodTest A.D A.poly) :
    Code (fun _ _ => True) (Predict fun P i => decide (A.answer P (s i) (w i))) (cost B a q) := by
  apply (report_code A s w).bind
  intro U
  by_cases hu : #U = anchors q
  · obtain ⟨j,hj,hw,ht⟩ := last_anchor s w hs hu
    let d := tip (w j)
    have he : d.val+1 = Rec.ht (w j) := tip_ht hw
    have ha := anchored A s w hs hu (d := d) (fun i hi => (ht _ hi).trans_eq he.symm)
    apply (profile_code (ha.profile_cover room hp hg) (D := Refine _ (Report A s w) U)
      (fun _ _ h => h.2.1)).bind
    intro R
    apply (responses _ (fun P => suffix P d) s w R room.m_le_q hb hd ho hg
      (fun _ _ h => h.2)).map (fun y i => if d.val+1 ≤ Rec.ht (w i) then y i else decide (i ∈ U))
    intro P S h y hy i hi
    have hr := h.1.2
    dsimp only
    split_ifs with htop
    · have hnone := (hr.1 j hj).1 d he
      have hw' : w i ≠ Rec.emp := by intro hf; simp [hf] at htop
      exact (hy i hi).trans (decide_eq_decide.mpr
        ((and_iff_right hw').trans (A.answer_tail htop hnone).symm))
    apply decide_eq_decide.mpr
    refine ⟨hr.1 i,fun h => by_contra fun hn => ?_⟩
    exact htop (he.trans_le ((hr.2 i hi h hn).2 j hj))
  apply Code.one (fun i => decide (i ∈ U))
  intro P S h i hi
  exact decide_eq_decide.mpr ⟨h.2.1 i,fun hh => by_contra fun hn => hu (h.2.2 i hi hh hn).1⟩

theorem short (room : Room n q m N L M u K)
    (hb : 0 < B) (hd : A.D.Good L M B C) (ho : OffsetBound A.D L M a)
    (hp : Pressure A.D A.color N) (hg : GoodTest A.D A.poly) :
    (A.rule hd.quota).Short (cost B a 1*q) := by
  rw [← cost_linear]
  intro I _ s w hs
  obtain ⟨M,hm,h⟩ := encode s w hs room hb hd ho hp hg
  exact ⟨M,hm,fun P S => h P S trivial⟩

end Quadratic.Encode

end
