import Quadratic.Law.Delay
import Quadratic.Law.Local

open Finset Filter NQT ShortRecords
open scoped Classical

noncomputable section

namespace Quadratic

variable {q m n M L : ℕ} {F K : Type} [Zero F] [Field K] [NeZero q] [NeZero m]
    {A : Tests n q m L M F K} {s : Tags q F} {P R w : Word q m}

omit [NeZero m] in
theorem live_multi (hw : w ≠ Rec.emp) (h : live w P) : multi (follow w P) (home w) :=
  ⟨_,rfl,visible_some.mpr ⟨by rw [follow_low _ _ le_rfl]; exact tip_mem hw,
    (later_high _ _ le_rfl).mpr h.2⟩⟩

namespace Tests

omit [Zero F] [Field K] in
theorem terminal_follow (A : Tests n q m L M F K) (hw : w ≠ Rec.emp) (h : live w P) :
    A.terminalCode (follow w P) (home w) = A.terminalCode P (home w) := by
  have he := active_temp hw h.2
  rw [temp,if_pos (live_multi hw h)] at he
  simp only [terminalCode,lastData,he]

omit [Zero F] [Field K] in
theorem offset_follow (A : Tests n q m L M F K) (hp : profile P = profile R)
    (w : Word q m) (e : Fin L) (x : K) :
    let o := zone M (home w)
    OffsetHit A.D (multiples M o (follow w P)) (version (follow w P)) (home w) e x ↔
      OffsetHit A.D (multiples M o R) (version R) (home w) e x := by
  have he (c) (hc : home w < c) : multi (follow w P) c ↔ multi P c :=
    multi_congr (fun _ hi => (follow_above w P hc).visible hi)
  apply offset_congr
  · intro c hc
    rw [mem_multiples,mem_multiples,he c hc,profile_multi hp c]
  intro c hm hc
  have hh := (mem_multiples.mp hm).2
  have ha := profile_agrees hp ((he c hc).mp hh)
  exact ((follow_above w P hc).version hh).trans (ha.version ((he c hc).mp hh))

def Probe (A : Tests n q m L M F K) (s : Tags q F) (R w : Word q m)
    (e : Fin L) (f : K × K) :=
  ∀ P, profile P = profile R → w ≠ Rec.emp → live w P →
    (A.delayed s (follow w P) (home w) ↔
      OffsetHit A.D (multiples M (zone M (home w)) R) (version R) (home w) e
        (affine f (A.terminalCode P (home w))))

/-- Choose one compatible history to define the affine function. A live
query may have come from any compatible history. The same function and
the same checking window are valid for all of them. -/
theorem probe [Fintype K] [NeZero L] (h : GoodTest A.D A.poly)
    (s : Tags q F) (R w : Word q m) : ∃ e f, A.Probe s R w e f := by
  by_cases hh : ∃ P, profile P = profile R ∧ w ≠ Rec.emp ∧ live w P
  · obtain ⟨P,hp,hw,hl⟩ := hh
    obtain ⟨e,f,hf⟩ := affine_delay h s (live_multi hw hl)
    refine ⟨e,f,fun T ht _ hx => ?_⟩
    have hm := match_follow (hp.trans ht.symm) (iff_of_true hl.2 hx.2)
    apply (hf _ hm).trans
    rw [A.terminal_follow hw hx]
    exact A.offset_follow ht w _ _
  exact ⟨0,0,fun P hp hw hl => (hh ⟨P,hp,hw,hl⟩).elim⟩

end Tests

end Quadratic

end
