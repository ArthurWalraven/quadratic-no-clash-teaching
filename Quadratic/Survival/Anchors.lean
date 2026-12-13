import Quadratic.Law.Tests

open Finset Filter NQT ShortRecords
open scoped Classical

noncomputable section

namespace Quadratic

variable {q m n M L N : ℕ} {F K : Type} [Zero F] [Zero K] [NeZero q] [NeZero m]
    {A : Tests n q m L M F K} {P R : Word q m} {d i j : Step q}
    {X : Set (Word q m)} {I : Finset (Tags q F)} {h o : ℕ}

/-- The anchors agree with the path from the indicated height on. -/
def Enter (A : Tests n q m L M F K) (P : Word q m) (h : ℕ) (I : Finset (Tags q F)) :=
  ∀ x ∈ I, ∃ s W, clip h s = x ∧ A.Accept s W ∧ ∀ i : Step q, h ≤ i.val → P i = W i

def Anchored (A : Tests n q m L M F K) (X : Set (Word q m)) (d : Step q) :=
  ∀ h : ℕ, d.val < h → ∃ I, #I = anchors q ∧ ∀ P ∈ X, Enter A P h I

omit [NeZero q] [NeZero m] in
theorem adj_lift (ha : Adj P i j) (he : ∀ a, i ≤ a → P a = R a) : Adj R i j :=
  ⟨by rw [← he i le_rfl]; exact ha.1,by rw [← he j ha.2.2.2.1.le]; exact ha.2.1,
    ha.2.2.1,ha.2.2.2.1,fun a hi hj => (he a hi.le).symm.trans (ha.2.2.2.2 _ hi hj)⟩

omit [NeZero q] [NeZero m] in
theorem portion_eq (r : Step q → ℕ) (hr : ∀ i, r i = o → h ≤ i.val)
    (he : ∀ a : Step q, h ≤ a.val → P a = R a) :
    portion r o (visible P) = portion r o (visible R) := by
  funext a
  by_cases ha : r a = o
  · have hh := hr _ ha
    have hl : later P a ↔ later R a := by
      constructor
      · rintro ⟨b,hb,hb',hp⟩
        exact ⟨b,hb,hb',by rwa [← he b (hh.trans hb'.le)]⟩
      rintro ⟨b,hb,hb',hp⟩
      exact ⟨b,hb,hb',by rwa [he b (hh.trans hb'.le)]⟩
    simp [portion,ha,visible,hl,he a hh]
  simp [portion,ha]

theorem Enter.paid (hx : Enter A P h I) (r : Step q → ℕ)
    (hr : ∀ i, r i = o → h ≤ i.val)
    (ha : ∀ s W i j, r i = o → A.Accept s W → Adj W i j → ∀ g, W j = some g →
      ¬ A.D.hit (block i) g (A.color (clip h s) (context r W i))) :
    Paid A.D A.color I (portion r o (visible P)) := by
  let V := portion r o (visible P)
  intro t ht
  obtain ⟨i,hi,hp⟩ := Rec.exists_top ht
  have ht' : i.val < t := (Rec.lt_ht hp).trans_le (Rec.ht_truncLt_le _ _)
  rw [Rec.truncLt_apply,if_pos ht'] at hp
  have ho : r i = o := by
    by_contra hn
    exact hp (if_neg hn)
  rw [portion,if_pos ho] at hp
  obtain ⟨j,hj⟩ := exists_adj hp
  obtain ⟨g,hg⟩ := Option.ne_none_iff_exists'.mp hj.2.1
  refine ⟨block i,g,fun x hx' => ?_⟩
  obtain ⟨s,W,rfl,hw,he⟩ := hx x hx'
  have he' : ∀ a, i ≤ a → P a = W a := fun a hi => he a ((hr _ ho).trans hi)
  have hj' := adj_lift hj he'
  have hm := ha _ _ _ _ ho hw hj' g ((he' j hj.2.2.2.1.le).symm.trans hg)
  have hv : Rec.truncLt (i.val+1) (Rec.truncLt t V) = Rec.truncLt t V :=
    Rec.truncLt_of_ht_le hi.ge
  rw [Rec.truncLt_truncLt,min_eq_left ht'] at hv
  rwa [paid_context r hj'.later,ho,← portion_eq r hr he,hv] at hm

theorem Anchored.pieces (hx : Anchored A X d) (hp : Pressure A.D A.color N)
    (ho : d.val < o*n) :
    Cover X (fun P => portion (piece n) o (visible P)) N := by
  obtain ⟨I,hi,he⟩ := hx _ ho
  refine ⟨_,hp I hi,fun P hP => mem_filter.mpr ⟨mem_univ _,(he P hP).paid (piece n) ?_ ?_⟩⟩
  · intro i h
    rw [← h]
    exact piece_le n i
  intro s W i j h ha hj g hg
  rw [← h]
  exact (ha _ _ hj _ hg).1

theorem Anchored.windows (hx : Anchored A X d) (hp : Pressure A.D A.color N)
    (ho : d.val < start q M o) :
    Cover X (fun P => portion (window M) o (visible P)) N := by
  obtain ⟨I,hi,he⟩ := hx _ ho
  refine ⟨_,hp I hi,fun P hP => mem_filter.mpr ⟨mem_univ _,(he P hP).paid (window M) ?_ ?_⟩⟩
  · intro i h
    rw [← h]
    exact start_le M i
  intro s W i j h ha hj g hg
  rw [← h]
  exact (ha _ _ hj _ hg).2.1

end Quadratic

end
