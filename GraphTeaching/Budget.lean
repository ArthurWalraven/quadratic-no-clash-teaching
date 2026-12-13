import GraphTeaching.Placement

/-!
# Nested data blocks and simultaneous preservation

The budget requires at least `i+1` selected positions in the level-`i` data
block, including positions labeled zero. It gives the extension quota even
when several selected coordinates carry the same nonempty record.
-/

open Finset NQT

namespace GraphTeaching

variable {σ : Layout} {k m h : ℕ} [NeZero m] {T : Finset (Rec k m)}

noncomputable def child (v : Grp σ m h) (S : Finset (Pt σ m (h + 1))) :=
  univ.filter fun c => ptMk v c ∈ S

theorem mem_child {v : Grp σ m h} {S : Finset (Pt σ m (h + 1))} {c : Pt σ m h} :
    c ∈ child v S ↔ ptMk v c ∈ S := by simp [child]

theorem card_inside (v : Grp σ m h) (S : Finset (Pt σ m (h + 1))) :
    #((child v S).image (ptMk v)) = #(child v S) :=
  card_image_of_injective _ fun _ _ he => (ptMk_inj.1 he).2

theorem inside_subset (v : Grp σ m h) (S : Finset (Pt σ m (h + 1))) :
    (child v S).image (ptMk v) ⊆ S := image_subset_iff.2 fun _ hc => mem_child.1 hc

def Budget : (h : ℕ) → Pt σ m h → Finset (Pt σ m h) → Prop
  | 0, _, S => 1 ≤ #S
  | h + 1, r, S => h + 2 ≤ #S ∧ Budget h (ptSnd r) (child (ptFst r) S)

theorem Budget.card {r : Pt σ m h} {S : Finset (Pt σ m h)} (hb : Budget h r S) :
    h + 1 ≤ #S := by
  cases h with
  | zero => exact hb
  | succ h => exact hb.1

theorem Budget.support {v : Grp σ m h} {y : Pt σ m h} {S : Finset (Pt σ m (h + 1))}
    (hb : Budget h y (child v S)) (hs : #S ≤ h + 1) :
    #(child v S) = h + 1 ∧ S = (child v S).image (ptMk v) := by
  have hc := hb.card
  have he := eq_of_subset_of_card_le (inside_subset v S) (by rw [card_inside]; exact hs.trans hc)
  have := congrArg Finset.card he
  rw [card_inside] at this
  exact ⟨le_antisymm (this.le.trans hs) hc, he.symm⟩

noncomputable def tag (T : Finset (Rec k m)) (h : ℕ) (r c : Pt σ m h) :=
  (recd σ T h r c).getD Rec.emp

theorem tag_mem (hT : IsRecTree T) (hk : h ≤ k) (r c : Pt σ m h) :
    tag T h r c ∈ T ∧ Rec.ht (tag T h r c) ≤ h := by
  unfold tag
  cases hr : recd σ T h r c with
  | none => exact ⟨hT.emp_mem, by simp⟩
  | some w => exact recd_mem hT hk hr

theorem Budget.low (hT : IsRecTree T) :
    ∀ {h : ℕ}, h ≤ k → ∀ {r : Pt σ m h} {S : Finset (Pt σ m h)}, Budget h r S →
      ∀ i ≤ h + 1, i ≤ #(S.filter fun c => Rec.ht (tag T h r c) < i) := by
  intro h
  induction h with
  | zero =>
    intro hk r S hb i hi
    by_cases hz : i = 0
    · simp [hz]
    rw [filter_eq_self.2 (fun c _ => (tag_mem hT hk r c).2.trans_lt (Nat.pos_of_ne_zero hz))]
    exact hi.trans hb.card
  | succ h ih =>
    intro hk r S hb i hi
    obtain ⟨v, y, rfl⟩ := exists_ptMk r
    by_cases ht : i ≤ h + 1
    · have hchild : Budget h y (child v S) := hb.2
      refine (ih (Nat.le_of_succ_le hk) hchild i ht).trans ?_
      apply card_le_card_of_injOn (ptMk v)
      · intro c hc
        obtain ⟨hs, hc⟩ := mem_filter.1 hc
        exact mem_filter.2 ⟨mem_child.1 hs, by simpa [tag] using hc⟩
      · exact fun _ _ _ _ he => (ptMk_inj.1 he).2
    rw [filter_eq_self.2 (fun c _ => (tag_mem hT hk (ptMk v y) c).2.trans_lt (lt_of_not_ge ht))]
    exact hi.trans hb.card

theorem Budget.copy (hT : IsRecTree T) (hE : ExtHyp T) (hk : h < k)
    {r : Pt σ m h} {S : Finset (Pt σ m h)} (hb : Budget h r S) (hs : #S = h + 1) :
    ∃ g : Fin m, ∀ c ∈ S, ext T (recd σ T h r c) h g ≠ none ↔ recd σ T h r c ≠ none := by
  let F := (S.image (tag T h r)).erase Rec.emp
  have hm (w) (hw : w ∈ F) : w ∈ T ∧ w ≠ Rec.emp ∧ Rec.ht w ≤ h := by
    obtain ⟨hne, ha⟩ := mem_erase.1 hw
    obtain ⟨c, _, rfl⟩ := mem_image.1 ha
    have := tag_mem hT hk.le r c
    exact ⟨this.1, hne, this.2⟩
  have quota (t : ℕ) : #(F.filter fun w => h + 1 - Rec.ht w ≤ t) ≤ t := by
    let i := h + 1 - t
    let P (c : Pt σ m h) := Rec.ht (tag T h r c) < i
    have hsub : (F.filter fun w => h + 1 - Rec.ht w ≤ t) ⊆
        (S.filter fun c => ¬ P c).image (tag T h r) := by
      intro w hw
      obtain ⟨hw, ht⟩ := mem_filter.1 hw
      obtain ⟨c, hc, rfl⟩ := mem_image.1 (mem_erase.1 hw).2
      refine mem_image.2 ⟨c, mem_filter.2 ⟨hc, ?_⟩, rfl⟩
      unfold P i
      omega
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    have hl : i ≤ #(S.filter P) := hb.low hT hk.le i (Nat.sub_le _ _)
    have he := card_filter_add_card_filter_not (s := S) P
    unfold i at hl
    omega
  obtain ⟨g, hg⟩ := hE h hk F (fun w hw => (hm w hw).1) (fun w hw => (hm w hw).2) quota
  refine ⟨g, fun c hc => ⟨ne_none_of_ext_ne_none, fun hn => ?_⟩⟩
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hn
  have he : Rec.snoc w h g ∈ T := by
    by_cases hwe : w = Rec.emp
    · subst w
      exact hT.snoc_emp_mem hk g
    apply hg
    exact mem_erase.2 ⟨hwe, mem_image.2 ⟨c, hc, by simp [tag, hw]⟩⟩
  rw [hw, ext_some_of_mem he]
  simp

end GraphTeaching
