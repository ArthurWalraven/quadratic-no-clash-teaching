import GraphTeaching.Feature
import GraphTeaching.Teaching

/-!
# List form of the extension hypothesis and literal data blocks
-/

open Finset NQT

namespace GraphTeaching

variable {k m : ℕ} {T : Finset (Rec k m)}

/-- Repetitions are permitted in the ordered list. Step `h+1` is stored at index `h`. -/
def Extension (T : Finset (Rec k m)) : Prop :=
  ∀ h < k, ∀ n : ℕ, ∀ W : Fin n → Rec k m,
    (∀ i, W i ∈ T ∧ W i ≠ Rec.emp ∧ Rec.ht (W i) ≤ h) →
    Monotone (fun i => h + 1 - Rec.ht (W i)) →
    (∀ i, i.val + 1 ≤ h + 1 - Rec.ht (W i)) →
    ∃ g : Fin m, ∀ i, Rec.snoc (W i) h g ∈ T

private theorem sorted_enum {α : Type*} [Fintype α] (f : α → ℕ) :
    ∃ e : Fin (Fintype.card α) ≃ α, Monotone (fun i => f (e i)) := by
  let index := Fintype.equivFin α
  let key (x : α) := toLex (f x, index x)
  have hi : Function.Injective key := fun _ _ he =>
    index.injective (congrArg (fun p => (ofLex p).2) he)
  let _ : LinearOrder α := LinearOrder.lift' key hi
  let order := Fintype.orderIsoFinOfCardEq α rfl
  exact ⟨order.toEquiv, fun i j hij =>
    Prod.Lex.monotone_fst (key (order i)) (key (order j)) (order.monotone hij)⟩

theorem extension_iff : Extension T ↔ ExtHyp T := by
  constructor
  · intro hE h hk F ht hv hq
    let gap (x : F) := h + 1 - Rec.ht x.val
    obtain ⟨order, hm⟩ := sorted_enum gap
    let W (i : Fin (Fintype.card F)) := (order i).val
    have hquota (i) : i.val + 1 ≤ h + 1 - Rec.ht (W i) := by
      rw [← Fin.card_Iic i]
      refine le_trans ?_ (hq (h + 1 - Rec.ht (W i)))
      apply card_le_card_of_injOn W
      · exact fun j hj => mem_filter.2 ⟨(order j).property, hm (mem_Iic.1 hj)⟩
      · exact fun _ _ _ _ h => order.injective (Subtype.ext h)
    obtain ⟨g, hg⟩ := hE h hk _ W (fun i => ⟨ht (order i).property, hv _ (order i).property⟩)
      hm hquota
    refine ⟨g, fun w hw => ?_⟩
    obtain ⟨i, hi⟩ := order.surjective ⟨w, hw⟩
    simpa [W, hi] using hg i
  · intro hE h hk n W hw _ hq
    let F := univ.image W
    have hf (w) (hm : w ∈ F) : w ∈ T ∧ w ≠ Rec.emp ∧ Rec.ht w ≤ h := by
      obtain ⟨i, _, rfl⟩ := mem_image.1 hm
      exact hw i
    have hcount (s : ℕ) : #(F.filter fun w => h + 1 - Rec.ht w ≤ s) ≤ s := by
      let J := univ.filter fun i : Fin n => i.val < s
      have hsub : (F.filter fun w => h + 1 - Rec.ht w ≤ s) ⊆ J.image W := by
        intro w h
        obtain ⟨hw, hs⟩ := mem_filter.1 h
        obtain ⟨i, _, rfl⟩ := mem_image.1 hw
        exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, (hq i).trans hs⟩, rfl⟩
      refine le_trans (card_le_card hsub) (card_image_le.trans ?_)
      exact (card_le_card_of_injOn Fin.val
        (fun _ hi => mem_range.2 (mem_filter.1 hi).2) Fin.val_injective.injOn).trans
        (card_range s).le
    obtain ⟨g, hg⟩ := hE h hk F (fun w h => (hf w h).1) (fun w h => (hf w h).2) hcount
    exact ⟨g, fun i => hg _ (mem_image_of_mem W (mem_univ i))⟩

variable {σ : Layout} {h : ℕ} [NeZero m]

/-- At the root the entire domain is available. Smaller blocks recursively follow the data. -/
noncomputable def block : (h : ℕ) → Pt σ m h → ℕ → Finset (Pt σ m h)
  | 0, _, _ => univ
  | h + 1, r, i => if i ≤ h then
      (block h (ptSnd r) i).image (ptMk (ptFst r)) else univ

theorem block_self (r : Pt σ m h) : block h r h = univ := by cases h <;> simp [block]

theorem block_inner (v : Grp σ m h) (y : Pt σ m h) {i : ℕ} (hi : i ≤ h) :
    block (h + 1) (ptMk v y) i = (block h y i).image (ptMk v) := by
  rw [block, if_pos hi, ptFst_mk, ptSnd_mk]

theorem block_count (v : Grp σ m h) (y : Pt σ m h) {i : ℕ} (hi : i ≤ h)
    (S : Finset (Pt σ m (h + 1))) :
    #(S ∩ block (h + 1) (ptMk v y) i) = #(child v S ∩ block h y i) := by
  have he : S ∩ block (h + 1) (ptMk v y) i = (child v S ∩ block h y i).image (ptMk v) := by
    rw [block_inner v y hi]
    ext p
    simp only [mem_inter, mem_image, mem_child]
    constructor
    · rintro ⟨hp, c, hc, rfl⟩
      exact ⟨c, ⟨hp, hc⟩, rfl⟩
    · rintro ⟨c, ⟨hp, hc⟩, rfl⟩
      exact ⟨hp, c, hc, rfl⟩
  rw [he, card_image_of_injective _ fun _ _ e => (ptMk_inj.1 e).2]

theorem budget_iff (r : Pt σ m h) (S : Finset (Pt σ m h)) :
    Budget h r S ↔ ∀ i ≤ h, i + 1 ≤ #(S ∩ block h r i) := by
  induction h with
  | zero => simp [Budget, block]
  | succ h ih =>
    obtain ⟨v, y, rfl⟩ := exists_ptMk r
    constructor
    · intro hb i hi
      by_cases hl : i ≤ h
      · rw [block_count v y hl]
        exact (ih y (child v S)).1 hb.2 i hl
      rw [show i = h + 1 by omega, block_self, inter_univ]
      exact hb.card
    · intro hall
      refine ⟨by simpa only [block_self, inter_univ] using hall _ le_rfl, (ih y _).2 ?_⟩
      intro i hi
      rw [ptFst_mk, ← block_count v y hi]
      exact hall i (hi.trans (Nat.le_succ h))

theorem record_in_block (hT : IsRecTree T) (hk : h ≤ k)
    {r c : Pt σ m h} {w : Rec k m} (hw : recd σ T h r c = some w) {i : ℕ} (hi : i ≤ h) :
    c ∈ block h r i ↔ Rec.ht w ≤ i := by
  induction h with
  | zero =>
    have := (recd_mem hT hk hw).2
    exact iff_of_true (by simp [block]) (this.trans (Nat.zero_le _))
  | succ h ih =>
    obtain ⟨v, y, rfl⟩ := exists_ptMk r
    obtain ⟨u, d, rfl⟩ := exists_ptMk c
    by_cases hl : i ≤ h
    · rw [block_inner v y hl]
      by_cases hu : u = v
      · subst u
        rw [recd_mk_self] at hw
        simpa [ptMk_inj] using ih (Nat.le_of_succ_le hk) hw hl
      rw [← side_of_ne y d hu] at hw
      have ht := (side_mem hT hk hw).2.2
      simp [ptMk_inj, Ne.symm hu, ht, hl]
    rw [show i = h + 1 by omega, block_self]
    exact iff_of_true (mem_univ _) (recd_mem hT hk hw).2

theorem record_height (hT : IsRecTree T) (hk : h ≤ k)
    {r c : Pt σ m h} {w : Rec k m} (hw : recd σ T h r c = some w) {i : ℕ} (hi : i < h) :
    Rec.ht w = i + 1 ↔ c ∈ block h r (i + 1) \ block h r i := by
  rw [mem_sdiff, record_in_block hT hk hw hi, record_in_block hT hk hw hi.le]
  omega

theorem quota (hT : IsRecTree T) (hE : Extension T) (hk : h < k)
    (y : Pt σ m h) (U : Finset (Pt σ m h)) (hc : #U = h + 1)
    (hb : ∀ i ≤ h, i + 1 ≤ #(U ∩ block h y i)) :
    ∃ g : Fin m, ∀ c ∈ U, ext T (recd σ T h y c) h g ≠ none ↔ recd σ T h y c ≠ none :=
  ((budget_iff y U).2 hb).copy hT (extension_iff.1 hE) hk hc

theorem nested_witness (hT : IsRecTree T) (hE : Extension T) (hk : h ≤ k)
    {tests : cls σ T h → Finset (Pt σ m h)} (hn : MutualTests.NonClashing tests) :
    ∃ r : Pt σ m h, ∀ i ≤ h, i + 1 ≤ #(tests (row T r) ∩ block h r i) := by
  obtain ⟨r, hr⟩ := witness hT (extension_iff.1 hE) hk hn
  exact ⟨r, (budget_iff _ _).1 hr⟩

end GraphTeaching
