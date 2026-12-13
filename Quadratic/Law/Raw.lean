import Quadratic.Law.Local

open Finset Filter NQT ShortRecords
open scoped Classical

noncomputable section

namespace Quadratic.Tests

variable {q m n M L : ℕ} {F K : Type} [Zero F] [Zero K] [NeZero q] [NeZero m]
    {A : Tests n q m L M F K} {s : Tags q F} {P R w : Word q m} {d : Step q}

theorem raw_transfer (hw : w ≠ Rec.emp) (h : profile P = profile R)
    (hl : later P (tip w) ↔ later R (tip w)) (ht : near P (tip w) ↔ near R (tip w))
    (hi : A.immediate s w P → A.immediate s w R)
    (hd : live w P → live w R →
      A.delayed s (follow w R) (home w) → A.delayed s (follow w P) (home w))
    (hp : A.raw s w P) : A.raw s w R := by
  refine ⟨(untied h hl ht).mp hp.1,?_⟩
  have he := match_follow h hl
  by_cases hx : live w P
  · have hy : live w R := ⟨mt (profile_multi h _).mpr hx.1,hl.mp hx.2⟩
    exact accept_of he hp.2 (home_pass hw hy hp (hi (raw_immediate hw hx hp)))
      (Or.inr (mt (hd hx hy) (no_delay hp.2 _)))
  have ha := match_home h hl hx
  refine accept_of he hp.2 ?_ (Or.inl ha)
  intro i j hb hr g hg
  apply A.inherits hp.2 hr (fun _ _ => rfl) _ hg
  intro a hj
  have hm : block a ≤ home w := (block_mono hj).trans_eq (hr.2.2.1.symm.trans hb)
  rcases hm.lt_or_eq with hm|hm
  · exact (follow_below w P hm _ rfl).trans (follow_below w R hm _ rfl).symm
  exact ha _ hm

theorem raw_iff (hw : w ≠ Rec.emp) (h : profile P = profile R)
    (hl : later P (tip w) ↔ later R (tip w)) (ht : near P (tip w) ↔ near R (tip w))
    (hi : A.immediate s w P ↔ A.immediate s w R)
    (hd : live w P → live w R →
      (A.delayed s (follow w P) (home w) ↔ A.delayed s (follow w R) (home w))) :
    A.raw s w P ↔ A.raw s w R :=
  ⟨raw_transfer hw h hl ht hi.mp (fun x y => (hd x y).mpr),
    raw_transfer hw h.symm hl.symm ht.symm hi.mpr (fun x y => (hd y x).mp)⟩

def answer (A : Tests n q m L M F K) (P : Word q m) (s : Tags q F) (w : Word q m) :=
  (∀ i : Step q, i.val+1 = Rec.ht w → P i = none) ∧ A.Accept s (Rec.merge (Rec.ht w) w P)

theorem answer_tail (A : Tests n q m L M F K) (hh : d.val+1 ≤ Rec.ht w) (hp : P d = none) :
    A.answer P s w ↔ A.raw s w (suffix P d) := by
  have hw : w ≠ Rec.emp := by rintro rfl; simp at hh
  have he := tip_ht hw
  have hd : d ≤ tip w := by change d.val ≤ (tip w).val; omega
  have hv : suffix P d (tip w) = P (tip w) := by
    rcases hd.lt_or_eq with h|h
    · exact suffix_high _ h
    rw [← h,suffix_low _ le_rfl,hp]
  have hw' : follow w (suffix P d) = Rec.merge (Rec.ht w) w P := by
    funext i
    rw [← he]
    rcases le_or_gt i (tip w) with hi|hi
    · exact (follow_low _ _ hi).trans (splice_low _ _ hi).symm
    rw [follow,splice_high _ _ hi,suffix_high _ (hd.trans_lt hi)]
    exact (splice_high _ _ hi).symm
  rw [answer,raw,hw',hv]
  exact and_congr_left' ⟨fun h => h _ he,fun h i hi => by rwa [tip_eq hi] at h⟩

end Quadratic.Tests

end
