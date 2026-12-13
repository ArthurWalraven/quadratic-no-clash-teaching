import ShortRecords.Window
import ShortRecords.Anchors

open Finset NQT
open scoped Classical

noncomputable section

namespace ShortRecords

variable {q m R r L a C₂ : ℕ} {K : Type} [Field K] [NeZero L] [NeZero m]
    {A : Law q m R r L K} {P T : Word q m} {o : ℕ}

def multipleSlots (L : ℕ) (P : Word q m) (o : ℕ) : Finset (Fin L) :=
  univ.filter fun j => ∃ b : Fin q, b.val = o*L+j.val ∧ multi P b

def rules (L : ℕ) (P : Word q m) (o : ℕ) (j : Fin L) : Option (Fin m) :=
  if h : o*L+j.val < q then stored P ⟨o*L+j.val,h⟩ else none

def histories (L : ℕ) (P : Word q m) (i : Fin (countWin q L)) := history L P (i.val*L)

omit [NeZero m] [NeZero L] in
theorem history_get (P : Word q m) {b : Fin q} {j : Fin L} {o : ℕ}
    (h : b.val = o + j.val) : history L P o j = temp P b := by
  have hh : o+j.val < q := by rw [← h];exact b.isLt
  simp only [history,dif_pos hh,show (⟨_,hh⟩ : Fin q) = b from Fin.ext h.symm]

omit [NeZero m] in
theorem histories_read (h : histories L P = histories L T) (b : Fin q) : temp P b = temp T b := by
  have hh := congrFun (congrFun h (winId L b)) (slot L b)
  have he : b.val = (winId L b).val * L + (slot L b).val := (origin_add L b).symm
  simpa only [histories,history_get _ he] using hh

omit [NeZero m] [NeZero L] in
theorem multiple_eq (h : settle P = settle T) (L o : ℕ) :
    multipleSlots L P o = multipleSlots L T o := by
  simp only [multipleSlots,mask_multi h]

omit [NeZero L] in
theorem rules_eq (h : settle P = settle T) (L o : ℕ) : rules L P o = rules L T o := by
  funext j
  simp only [rules,stored,(settle_eq.mp h).1]

omit [NeZero m] [NeZero L] in
theorem history_absent (P : Word q m) (o : ℕ) (j : Fin L)
    (hj : j ∉ multipleSlots L P o) : history L P (o*L) j = none := by
  unfold history
  split_ifs with h
  · have hm : ¬ multi P ⟨_,h⟩ := fun hm =>
      hj (mem_filter.mpr ⟨mem_univ _,⟨_,h⟩,rfl,hm⟩)
    exact if_neg hm
  · rfl

omit [NeZero L] in
theorem version_read (P : Word q m) {b : Fin q} {j : Fin L} {o : ℕ}
    (h : b.val = o * L + j.val) (hm : multi P b) :
    second (rules L P o) (history L P (o*L)) j = version P b := by
  have hh : o*L+j.val < q := by rw [← h];exact b.isLt
  rw [second,rules,dif_pos hh,show (⟨_,hh⟩ : Fin q) = b from Fin.ext h.symm,
    history_get P h]
  exact (second_recover hm).symm

omit [NeZero m] in
theorem history_agrees (h : ∀ b : Fin q, b.val/L = o → Agrees P T b) :
    history L P (o*L) = history L T (o*L) := by
  funext j
  unfold history
  split_ifs with hb
  · have he := (slot_index (b := ⟨_,hb⟩) (o := o) (j := j) rfl).2.2
    exact (h ⟨_,hb⟩ he).temp
  · rfl

theorem oracle_check (ha : A.Accept P) (h : ∀ b : Fin q, b.val/L = o → Agrees P T b)
    (j : Fin L) (hj : j ∈ multipleSlots L T o) :
    A.oracle (prior P (o*L)) j (history L T (o*L)) ∉
      cube (A.F (second (rules L T o) (history L T (o*L)) j)) := by
  obtain ⟨b,hb,hm⟩ := (mem_filter.mp hj).2
  obtain ⟨ho,hs,hh⟩ := slot_index hb
  have he := h b hh
  have hp := (multi_congr fun _ h => he.visible h).mpr hm
  have hr := A.checked ha hp
  rw [Law.read,ho,hs,he.version hp,history_agrees h] at hr
  rw [version_read T hb hm]
  exact hr

/-- Upper bound on histories surviving the tests from any `a` distinct entering states. -/
def Law.Survival (A : Law q m R r L K) (a C₂ : ℕ) :=
  ∀ (I : Finset (Settled q m)), #I = a →
    ∀ (M : Finset (Fin L)) (G : Fin L → Option (Fin m)),
      #(univ.filter (survives A.F A.oracle I M G)) ≤ 2^(C₂*L)

variable [NeZero q] {D : Set (Word q m)} {W : Finset (Word q m)}
  {e : Bool} {c d : Step q}

omit [NeZero L] [NeZero m] in
theorem later_agrees (P w : Word q m) (h : tip w ≤ d) (ho : (block d).val/L < o)
    (b : Fin q) (hb : b.val/L = o) : Agrees (follow w P) (suffix P d) b := by
  have hl : block d < b := lt_of_not_ge fun h' =>
    (not_lt_of_ge (Nat.div_le_div_right (show b.val ≤ (block d).val from h'))) (ho.trans_eq hb.symm)
  intro a ha
  exact ((follow_above w P ((block_mono h).trans_lt hl)) a ha).trans
    ((agrees_above Rec.emp P hl) a ha).symm

omit [NeZero m] in
theorem later_edge (w : Word q m) (h : tip w ≤ d) (ho : (block d).val/L < o) :
    edge w ≤ o*L := by
  have hi : (block d).val < o*L := (Nat.div_lt_iff_lt_mul (NeZero.pos L)).mp ho
  exact lt_of_le_of_lt (show (block (tip w)).val ≤ (block d).val from block_mono h) hi

omit [NeZero m] [NeZero q] in
theorem earlier_history (P : Word q m) (ho : o < (block d).val/L) :
    history L (suffix P d) (o*L) = fun _ => none := by
  funext j
  apply history_absent
  intro hj
  obtain ⟨b,hb,hm⟩ := (mem_filter.mp hj).2
  obtain ⟨i,hi,hp⟩ := multi_occ hm
  have he : b.val/L = o := (slot_index hb).2.2
  have hh : block d ≤ b := (block_mono (suffix_lt hp).le).trans_eq hi
  exact (not_lt_of_ge (Nat.div_le_div_right hh)) (he ▸ ho)

theorem Anchors.window (h : Anchors A D W e) (h₁ : #W = a)
    (hor : A.Survival a C₂)
    (hc : ∀ w ∈ W, c ≤ tip w) (hd : ∀ w ∈ W, tip w ≤ d)
    (ho : (block d).val/L < o) (hcd : c ≤ d)
    (hm : ∀ P ∈ D, ∀ T ∈ D, later P d ↔ later T d)
    (he : ∀ P ∈ D, ∀ T ∈ D, settle (suffix P c) = settle (suffix T c)) :
    Cover D (fun P => history L (suffix P d) (o*L)) (2^(C₂*L)) := by
  by_cases hn : D.Nonempty
  · obtain ⟨T,ht⟩ := hn
    let B := W.image fun w => prior (follow w T) (o*L)
    have hB : #B = a :=
      (card_image_of_injOn (h.inj ht (fun w hw => later_edge w (hd _ hw) ho))).trans h₁
    let M := multipleSlots L (suffix T d) o
    let G := rules L (suffix T d) o
    refine ⟨_,hor B hB M G,?_⟩
    intro P hp
    have hs : settle (suffix T d) = settle (suffix P d) :=
      settle_lower _ hcd (hm T ht P hp) (he T ht P hp)
    have hM : M = multipleSlots L (suffix P d) o := multiple_eq hs _ _
    have hG : G = rules L (suffix P d) o := rules_eq hs _ _
    rw [hM,hG]
    refine mem_filter.mpr ⟨mem_univ _,history_absent _ _,?_⟩
    intro γ hγ j hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hγ
    have hw' : settle (follow w T) = settle (follow w P) := settle_lower w (hc _ hw) ((h.mode _ hw _ ht).trans (h.mode _ hw _ hp).symm)
      (he T ht P hp)
    rw [prior_of_settle hw' _]
    exact oracle_check (Law.follows (h.positive _ hw _ hp)) (later_agrees P w (hd _ hw) ho) j hj
  exact (Cover.singleton (fun x hx => (hn ⟨x,hx⟩).elim)).weaken (Nat.one_le_pow _ _ (by decide))

end ShortRecords
