import Quadratic.Law.Raw
import Quadratic.Survival.Profile
import OrdinaryRecords.Code

open Finset Filter NQT ShortRecords ShortRecords.Sample
open scoped Classical

noncomputable section

namespace Quadratic.Encode

variable {q m n M L : ℕ} {F K I : Type} [Zero F] [Zero K] [NeZero q] [NeZero m]
    (A : Tests n q m L M F K) (s : I → Tags q F) (w : I → Word q m)

def Separated : Prop :=
  ∀ i j, Agree (max (Rec.ht (w i)) (Rec.ht (w j))) (s i) (s j) → i = j

def Fits (U : Finset I) : Set (Word q m) :=
  {P | ∀ i ∈ U, A.answer P (s i) (w i)}

def Report (P : Word q m) (S U : Finset I) :=
  P ∈ Fits A s w U ∧ ∀ i ∈ S, A.answer P (s i) (w i) → i ∉ U →
    #U = anchors q ∧ ∀ j ∈ U, Rec.ht (w j) ≤ Rec.ht (w i)

theorem report_code :
    Code (fun _ _ => True) (Report A s w) (anchors q) := by
  apply Code.subset
  intro P S _
  let T := S.filter fun i => A.answer P (s i) (w i)
  by_cases h : anchors q ≤ #T
  · obtain ⟨U,hu,hc,he⟩ := exists_lowest (fun i => Rec.ht (w i)) T _ h
    refine ⟨U,hu.trans (filter_subset _ _),hc.le,fun i hi => (mem_filter.mp (hu hi)).2,?_⟩
    exact fun i hi hp hn => ⟨hc,fun j hj => he j hj i
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi,hp⟩,hn⟩)⟩
  exact ⟨T,filter_subset _ _,le_of_not_ge h,fun i hi => (mem_filter.mp hi).2,
    fun i hi hp hn => (hn (mem_filter.mpr ⟨hi,hp⟩)).elim⟩

omit [NeZero m] [Zero F] in
theorem last_anchor (hs : Separated s w) {U : Finset I} (hu : #U = anchors q) :
    ∃ j ∈ U, w j ≠ Rec.emp ∧ ∀ i ∈ U, Rec.ht (w i) ≤ Rec.ht (w j) := by
  have hh : 1 < #U := by rw [hu,anchors]; have := NeZero.pos q; omega
  obtain ⟨j,hj,hmax⟩ := U.exists_max_image (fun i => Rec.ht (w i))
    (card_pos.mp (by omega))
  refine ⟨j,hj,?_,hmax⟩
  intro he
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hh
  have h := max_le (hmax _ hx) (hmax _ hy)
  rw [he,Rec.ht_emp] at h
  exact hxy (hs x y (fun i hi => False.elim (Nat.not_lt_zero _ (hi.trans_le h))))

theorem anchored (hs : Separated s w) {U : Finset I} (hu : #U = anchors q)
    {d : Step q} (ht : ∀ i ∈ U, Rec.ht (w i) ≤ d.val+1) : Anchored A (Fits A s w U) d := by
  intro h hh
  have ht' (i) (hi : i ∈ U) : Rec.ht (w i) ≤ h := (ht i hi).trans hh
  refine ⟨U.image (fun i => clip h (s i)),?_,?_⟩
  · refine (card_image_iff.mpr ?_).trans hu
    intro i hi j hj he
    exact hs i j (fun a ha => clip_eq.mp he a
      (ha.trans_le (max_le (ht' i hi) (ht' j hj))))
  intro P hp x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  refine ⟨s i,_,rfl,(hp i hi).2,?_⟩
  intro a ha
  exact (if_neg (not_lt.mpr ((ht' i hi).trans ha))).symm

omit [NeZero q] [NeZero m] in
theorem profile_code {D : Domain (Word q m) I} {X : Set (Word q m)}
    {d : Step q} (h : Cover X (fun P => profile (suffix P d)) (2^(1100*q)))
    (hx : ∀ P S, D P S → P ∈ X) :
    Code D (fun P _ R => profile (suffix P d) = profile R) (1100*q) := by
  obtain ⟨Y,hy,he⟩ := h
  refine Code.finite (Y.image (Function.invFun profile)) (card_image_le.trans hy) ?_
  intro P S hp
  exact ⟨_,mem_image_of_mem _ (he _ (hx _ _ hp)),Function.apply_invFun_apply.symm⟩

end Quadratic.Encode

end
