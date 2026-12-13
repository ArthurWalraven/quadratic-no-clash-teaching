import Quadratic.Survival.Pieces
import Quadratic.Survival.Batches

/-!
The summary keeps every multiple block exactly. It does not say which
of the remaining blocks contain a single letter.
-/

open Finset Filter NQT ShortRecords
open scoped Classical

noncomputable section

namespace Quadratic

variable {q m n M L N u : ℕ} {F K : Type} [Zero F] [Field K] [Fintype K]
    {A : Tests n q m L M F K} {P R : Word q m} {d : Step q}
    {X : Set (Word q m)} {o : ℕ} {b : Fin q}

def profile (P : Word q m) := (visible P,temp P)

theorem profile_multi (hp : profile P = profile R) (b : Fin q) : multi P b ↔ multi R b :=
  multi_congr (fun _ _ => congrFun (Prod.mk.inj hp).1 _)

theorem profile_agrees (hp : profile P = profile R) (hm : multi P b) : Agrees P R b := by
  apply agrees_of_terminal (fun _ _ => congrFun (Prod.mk.inj hp).1 _)
  simpa only [temp,if_pos hm,if_pos ((profile_multi hp _).mp hm)] using
    congrFun (Prod.mk.inj hp).2 b

def brief (M o : ℕ) (P : Word q m) :=
  (portion (window M) o (visible P),fun b => if zone M b = o then temp P b else none)

theorem window_visible (hv : portion (window M) o (visible P) =
    portion (window M) o (visible R)) (hb : zone M b = o) (i : Step q) (hi : block i = b) :
    visible P i = visible R i := by
  simpa only [portion,window,hi,if_pos hb] using congrFun hv i

theorem window_multiples (hv : portion (window M) o (visible P) =
    portion (window M) o (visible R)) : multiples M o P = multiples M o R := by
  ext b
  rw [mem_multiples,mem_multiples]
  exact and_congr_right (fun hb => multi_congr (window_visible hv hb))

variable [NeZero q] [NeZero m] [NeZero L] [NeZero M]

theorem Anchored.brief (hx : Anchored A X d) (room : Room n q m N L M u K)
    (hp : Pressure A.D A.color N) (hg : GoodTest A.D A.poly) (ho : d.val < start q M o) :
    Cover X (brief M o) (2^(529*M)) := by
  have hn := room.nsize.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left 6 room.within))
  have hs := ((hx.windows hp ho).weaken hn).pair (Tests.packet_cover room hx hg ho)
  rw [←pow_add,show 6*M+523*M = 529*M by omega] at hs
  apply hs.determines
  intro P _ R _ he
  obtain ⟨hv,ht⟩ := Prod.mk.inj he
  refine Prod.ext hv ?_
  funext b
  dsimp only [Quadratic.brief]
  split_ifs with hb
  · have hm := window_multiples hv
    have hh := multi_congr (window_visible hv hb)
    by_cases h : multi P b
    · exact (show Agrees P R b from agrees_of_terminal (window_visible hv hb)
        (Tests.terminal_eq room hm ht (mem_multiples.mpr ⟨hb,h⟩))).temp
    simp [temp,h,mt hh.mpr h]
  rfl

def future (M : ℕ) (d : Step q) (P : Word q m) (o : Fin (countWin q M)) :=
  if window M d < o.val then brief M o.val P else brief M o.val Rec.emp

theorem Anchored.future_cover (hx : Anchored A X d) (room : Room n q m N L M u K)
    (hp : Pressure A.D A.color N) (hg : GoodTest A.D A.poly) :
    Cover X (future M d) (2^(1058*q)) := by
  have hf (o : Fin (countWin q M)) : Cover X (fun P => future M d P o) (2^(529*M)) := by
    unfold future
    split_ifs with h
    · apply hx.brief room hp hg
      rw [window_div] at h
      rw [start,mul_assoc]
      exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos (NeZero.pos M) (NeZero.pos q))).mp h
    exact (Cover.singleton (fun _ _ _ _ => rfl)).weaken Nat.one_le_two_pow
  have hh := Cover.pi (f := future M d) hf
  rw [prod_const,card_univ,Fintype.card_fin,←pow_mul] at hh
  refine hh.weaken (Nat.pow_le_pow_right (by decide) ?_)
  rw [mul_assoc,mul_comm M,show 1058*q = 529*(2*q) by omega]
  exact Nat.mul_le_mul_left _ (window_bound _ _ room.m_le_q)

omit [NeZero q] [NeZero m] [NeZero L] [NeZero M] in
theorem recover (hc : portion (window M) (window M d) (suffix P d) =
      portion (window M) (window M d) (suffix R d))
    (hf : future M d P = future M d R) : profile (suffix P d) = profile (suffix R d) := by
  have hb (b : Fin q) : (∀ i, block i = b → visible (suffix P d) i = visible (suffix R d) i) ∧
      temp (suffix P d) b = temp (suffix R d) b := by
    by_cases h : window M d < zone M b
    · have hlt : block d < b := lt_of_not_ge fun h' => h.not_ge (Nat.div_le_div_right h')
      have hp := agrees_above Rec.emp P hlt
      have hr := agrees_above Rec.emp R hlt
      have he := congrFun hf (winId M b)
      have hd : (winId M b).val = zone M b := rfl
      simp only [future,hd,if_pos h,brief,Prod.mk.injEq] at he
      refine ⟨fun i hi => (hp.visible hi).trans ((window_visible he.1 rfl i hi).trans
        (hr.visible hi).symm),hp.temp.trans (Eq.trans ?_ hr.temp.symm)⟩
      simpa using congrFun he.2 b
    have ha : Agrees (suffix P d) (suffix R d) b := by
      intro i hi
      have hh : window M i = zone M b := by rw [window,hi]
      rcases (le_of_not_gt h).lt_or_eq with he|he
      · have hi : i ≤ d := le_of_not_gt fun h' => he.not_ge ((window_mono M h'.le).trans_eq hh)
        rw [suffix_low _ hi,suffix_low _ hi]
      simpa only [portion,if_pos (hh.trans he)] using congrFun hc i
    exact ⟨fun _ hi => ha.visible hi,ha.temp⟩
  exact Prod.ext (funext fun i => (hb _).1 i rfl) (funext fun b => (hb b).2)

theorem Anchored.profile_cover [NeZero n] (hx : Anchored A X d) (room : Room n q m N L M u K)
    (hp : Pressure A.D A.color N) (hg : GoodTest A.D A.poly) :
    Cover X (fun P => profile (suffix P d)) (2^(1100*q)) := by
  have hh := (hx.current_cover hp room).pair (hx.future_cover room hp hg)
  rw [←pow_add] at hh
  exact (hh.determines fun _ _ _ _ he => recover (Prod.mk.inj he).1 (Prod.mk.inj he).2).weaken
    (Nat.pow_le_pow_right (by decide) (by omega))

end Quadratic

end
