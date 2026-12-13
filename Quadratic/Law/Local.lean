import Quadratic.Law.Compare
import Quadratic.Survival.Profile

open Finset Filter NQT ShortRecords
open scoped Classical

noncomputable section

namespace Quadratic

variable {q m n M L : ℕ} {F K : Type} [Zero F] [Zero K] [NeZero q] [NeZero m]
    {A : Tests n q m L M F K} {s : Tags q F} {P R w : Word q m} {i j : Step q}

def near (P : Word q m) (i : Step q) := ∃ j, block j = block i ∧ i ≤ j ∧ P j ≠ none

def live (w P : Word q m) := ¬ multi P (home w) ∧ later P (tip w)

omit [NeZero m] in
theorem no_tie (h : live w P) : P (tip w) = none :=
  Classical.byContradiction fun hn => h.1 ⟨_,rfl,visible_some.mpr ⟨hn,h.2⟩⟩

omit [NeZero q] [NeZero m] in
theorem outside (h : ¬ later P i) : P i = none ↔ ¬near P i := by
  constructor
  · rintro hp ⟨j,hb,hj,hp'⟩
    exact h ⟨j,hb,hj.lt_of_ne (by rintro rfl; contradiction),hp'⟩
  exact fun hn => Classical.byContradiction fun hp => hn ⟨_,rfl,le_rfl,hp⟩

omit [NeZero m] in
theorem untied (hp : profile P = profile R) (hl : later P (tip w) ↔ later R (tip w))
    (ht : near P (tip w) ↔ near R (tip w)) : P (tip w) = none ↔ R (tip w) = none := by
  by_cases hm : multi P (home w)
  · rw [profile_agrees hp hm (tip w) rfl]
  by_cases hh : later P (tip w)
  · exact iff_of_true (no_tie ⟨hm,hh⟩)
      (no_tie ⟨mt (profile_multi hp _).mpr hm,hl.mp hh⟩)
  rw [outside hh,outside (mt hl.mpr hh),ht]

omit [NeZero m] in
theorem match_follow (hp : profile P = profile R) (hl : later P (tip w) ↔ later R (tip w)) :
    MatchExcept (follow w P) (follow w R) (home w) := by
  constructor
  · funext i
    rcases le_or_gt i (tip w) with hi|hi
    · exact visible_low _ hi hl
    rw [follow,follow,visible_high _ _ hi,visible_high _ _ hi]
    exact congrFun (Prod.mk.inj hp).1 i
  intro b hb hm
  rcases hb.lt_or_gt with h|h
  · intro i hi
    exact ((follow_below w P h) i hi).trans ((follow_below w R h) i hi).symm
  have hh := follow_above w P h
  have hu := profile_agrees hp ((multi_congr fun _ hi => hh.visible hi).mp hm)
  exact follow_other h h hu

omit [NeZero m] in
theorem match_home (hp : profile P = profile R) (hl : later P (tip w) ↔ later R (tip w))
    (hd : ¬ live w P) : Agrees (follow w P) (follow w R) (home w) := by
  by_cases hm : multi P (home w)
  · intro i hi
    rcases le_or_gt i (tip w) with h|h
    · rw [follow_low _ _ h,follow_low _ _ h]
    rw [follow,follow,splice_high _ _ h,splice_high _ _ h,profile_agrees hp hm _ hi]
  have hn : ¬ later P (tip w) := fun h => hd ⟨hm,h⟩
  exact fun i hi => (follow_home hn i hi).trans (follow_home (mt hl.mpr hn) i hi).symm

theorem jump (hw : w ≠ Rec.emp) (h : live w P) :
    ∃ j, Adj (follow w P) (tip w) j ∧ follow w P j = some (lastData P (home w)).2 := by
  obtain ⟨j,hj,hij,hp⟩ := h.2
  obtain ⟨g,hg⟩ := Option.ne_none_iff_exists'.mp hp
  have hh : Last P (home w) (j,g) :=
    ⟨hj,hg,fun he => h.1 ⟨j,hj,visible_some.mpr ⟨hp,he⟩⟩⟩
  have hy : follow w P j = some g := (splice_high _ _ hij).trans hg
  refine ⟨j,⟨by rw [follow_low _ _ le_rfl]; exact tip_mem hw,by simp [hy],
    hj.symm,hij,?_⟩,by simpa only [lastData,terminal_some.mpr hh,Option.getD_some] using hy⟩
  intro a hi ha
  rw [follow,splice_high _ _ hi]
  exact Classical.byContradiction fun hn =>
    ha.ne (single_left h.1 (step_between hi.le ha.le hj.symm) hj hn hp)

namespace Tests

def immediate (A : Tests n q m L M F K) (s : Tags q F) (w P : Word q m) :=
  A.pass s w (tip w) (lastData P (home w)).2

def raw (A : Tests n q m L M F K) (s : Tags q F) (w P : Word q m) :=
  P (tip w) = none ∧ A.Accept s (follow w P)

theorem raw_immediate (hw : w ≠ Rec.emp) (h : live w P) (hp : A.raw s w P) :
    A.immediate s w P := by
  obtain ⟨j,hj,hg⟩ := jump hw h
  exact (A.pass_eq (fun _ _ => rfl) (fun _ ha => follow_low w P ha)).mp (hp.2 _ _ hj _ hg)

theorem home_pass (hw : w ≠ Rec.emp) (h : live w R) (hp : A.raw s w P)
    (hi : A.immediate s w R) : A.localPass s (follow w R) (home w) := by
  intro i j hb ha g hg
  rcases le_or_gt j (tip w) with hj|hj
  · exact A.inherits hp.2 ha (fun _ _ => rfl) (fun a h =>
      (follow_low w P (h.trans hj)).trans (follow_low w R (h.trans hj)).symm) hg
  obtain ⟨k,hk,hg'⟩ := jump hw h
  have hm : R j ≠ none := by rw [← splice_high w R hj]; exact ha.2.1
  have hm' : R k ≠ none := by rw [← splice_high w R hk.2.2.2.1]; exact hk.2.1
  obtain rfl := single_left h.1 (ha.2.2.1.symm.trans hb) hk.2.2.1.symm hm hm'
  obtain rfl := ha.left_eq hk
  obtain rfl := Option.some.inj (hg.symm.trans hg')
  exact (A.pass_eq (fun _ _ => rfl) (fun _ hu => follow_low w R hu)).mpr hi

end Tests

end Quadratic

end
