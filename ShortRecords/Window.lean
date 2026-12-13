import ShortRecords.Future

open Finset NQT
open scoped Classical

noncomputable section

namespace ShortRecords

variable {q m R r L : ℕ} {K : Type} [Field K] [NeZero m] [NeZero q] [NeZero L]
  {w P : Word q m} {b : Fin q}

def countWin (q L : ℕ) := q/L + 1

def winId (L : ℕ) (b : Fin q) : Fin (countWin q L) :=
  ⟨b.val/L,Nat.lt_succ_of_le (Nat.div_le_div_right b.isLt.le)⟩

omit [NeZero q] [NeZero L] in
theorem window_origin (L : ℕ) (b : Fin q) : origin L b = (winId L b).val * L := rfl

omit [NeZero q] in
theorem window_bound (q L : ℕ) (h : L ≤ q) : countWin q L * L ≤ 2*q := by
  rw [countWin,Nat.add_mul,one_mul]
  have := Nat.div_mul_le_self q L
  omega

omit [NeZero q] in
theorem win_index (b : Fin q) : b.val/L * L + (slot L b).val = b.val := origin_add _ _

omit [NeZero q] in
theorem slot_index {o : ℕ} {j : Fin L} {b : Fin q} (h : b.val = o*L+j.val) :
    origin L b = o*L ∧ slot L b = j ∧ (winId L b).val = o := by
  have he : b.val/L = o := by
    rw [h,Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (NeZero.pos L),
      Nat.div_eq_of_lt j.isLt,zero_add]
  have ho : origin L b = o*L := congrArg (· * L) he
  refine ⟨ho,Fin.ext ?_, he⟩
  have hh := origin_add L b
  rw [ho,h] at hh
  exact Nat.add_left_cancel hh

def lastVector (L : ℕ) (P : Word q m) (o : ℕ) : History (levels q) m L :=
  fun j => if h : o+j.val < q then terminal P ⟨o+j.val,h⟩ else none

def versionsAt (L : ℕ) (P : Word q m) (o : ℕ) (j : Fin L) : Fin m :=
  if h : o+j.val < q then version P ⟨o+j.val,h⟩ else 0

def shape (P : Word q m) := fun b => decide (multi P b)

def asks (L : ℕ) [NeZero L] (s : Fin q → Bool) (w : Word q m) : Finset (Fin L) :=
  univ.filter fun j => ∃ b, home w < b ∧ origin L (home w) = origin L b ∧
    s b = true ∧ slot L b = j

def sourceBlock (s : Fin q → Bool) (a : Bool) (w : Word q m) (b : Fin q) :
    Option (Slot (levels q) m) :=
  if b < home w then some (temp w b)
  else if b = home w then if a then none else some (temp w b)
  else if s b then none else some none

def source (L : ℕ) (s : Fin q → Bool) (a : Bool) (w : Word q m) (j : Fin L) :=
  let n := origin L (home w) + j.val
  if h : n < q then sourceBlock s a w ⟨n,h⟩ else some none

omit [NeZero q] in
theorem versionsAt_slot (P : Word q m) (b : Fin q) :
    versionsAt L P (origin L b) (slot L b) = version P b := by
  have h : origin L b + (slot L b).val < q := by rw [origin_add]; exact b.isLt
  simp only [versionsAt,dif_pos h,show (⟨_,h⟩ : Fin q) = b from Fin.ext (origin_add _ _)]

omit [NeZero m] in
theorem active_temp (hw : w ≠ Rec.emp) (h : later P (tip w)) :
    temp (follow w P) (home w) = terminal P (home w) := by
  have hm : multi (follow w P) (home w) :=
    ⟨_,rfl,visible_some.mpr ⟨by rw [follow_low _ _ le_rfl];exact tip_mem hw,
      (later_high _ _ le_rfl).mpr h⟩⟩
  obtain ⟨j,hb,hj,hp⟩ := h
  obtain ⟨x,hx⟩ := exists_last (P := P) (b := home w) ⟨j,hb,hp⟩
  have ht := hj.trans_le (hx.bound hb hp)
  rw [temp,if_pos hm,terminal_some.mpr hx,terminal_some]
  exact ⟨hx.1,(splice_high _ _ ht).trans hx.2.1,mt (later_high _ _ ht.le).mp hx.2.2⟩

omit [NeZero m] in
theorem sourceBlock_value (P : Word q m) (hw : w ≠ Rec.emp) (b : Fin q) :
    (sourceBlock (shape P) (decide (later P (tip w))) w b).getD (terminal P b) =
      temp (follow w P) b := by
  unfold sourceBlock
  rcases lt_trichotomy b (home w) with hb|hb|hb
  · rw [if_pos hb]
    exact (follow_below w P hb).temp.symm
  · subst b
    by_cases h : later P (tip w)
    · simp [h,active_temp hw h]
    · simp [h,(follow_home h).temp]
  · have hh := (follow_above w P hb).temp
    rw [hh]
    by_cases hm : multi P b <;>
      simp [not_lt_of_ge hb.le,ne_of_gt hb,shape,hm,temp]

omit [NeZero m] in
theorem source_value (P : Word q m) (hw : w ≠ Rec.emp) (L : ℕ) :
    (fun j => (source L (shape P) (decide (later P (tip w))) w j).getD
      (lastVector L P (origin L (home w)) j)) =
      history L (follow w P) (origin L (home w)) := by
  funext j
  simp only [source,lastVector,history]
  split_ifs
  · exact sourceBlock_value _ hw _
  · rfl

namespace Law

theorem eligibility (A : Law q m R r L K) (P : Word q m) (hw : w ≠ Rec.emp) :
    A.Eligible P w ↔
      eligible A.F A.oracle (prior w (origin L (home w))) (asks L (shape P) w)
        (source L (shape P) (decide (later P (tip w))) w)
        (lastVector L P (origin L (home w)),versionsAt L P (origin L (home w))) := by
  have he := prior_mono (follow_prior w P) (origin_le L (home w))
  unfold ShortRecords.eligible
  simp only [source_value _ hw L]
  constructor
  · intro h j hj
    obtain ⟨b,hb,ho,hm,rfl⟩ := (mem_filter.mp hj).2
    have ha := follow_above w P hb
    have hm' : multi P b := of_decide_eq_true hm
    have h₁ := (multi_congr fun _ h => ha.visible h).mpr hm'
    have hh := h b hb ho h₁
    unfold read at hh
    rw [← ho,he,ha.version h₁] at hh
    rw [ho,versionsAt_slot,← ho]
    exact hh
  · intro h b hb ho hm
    have ha := follow_above w P hb
    have h₁ := (multi_congr fun _ h => ha.visible h).mp hm
    have hh := h (slot L b)
      (mem_filter.mpr ⟨mem_univ _,b,hb,ho,decide_eq_true h₁,rfl⟩)
    rw [ho,versionsAt_slot,← ho] at hh
    rw [read,← ho,he,ha.version hm]
    exact hh

end Law

end ShortRecords
