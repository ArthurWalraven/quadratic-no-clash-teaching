import MutualTests.Construction
import NearQuadraticTeaching.Teaching

/-!
# Teaching against a specified set of rivals

At a fixed row, mark a set of eligible rivals. The chain inequality from
the teaching proof still holds when every level has an eligible replacement
in each version and the seed has an eligible change.
-/

open Finset NQT

namespace MutualTests

variable {σ : Params} {k m : ℕ}

/-- The point of level `h + 1` with first component `v` and second component `y`. -/
def ptMk {h : ℕ} (v : Grp σ m h) (y : Pt σ m h) : Pt σ m (h + 1) := (v, y)

/-- The first component (center of a row, block of a coordinate). -/
def ptFst {h : ℕ} (p : Pt σ m (h + 1)) : Grp σ m h := Prod.fst (α := Grp σ m h) (β := Pt σ m h) p

/-- The second component (data of a row, position of a coordinate inside its block). -/
def ptSnd {h : ℕ} (p : Pt σ m (h + 1)) : Pt σ m h := Prod.snd (α := Grp σ m h) (β := Pt σ m h) p

@[simp] theorem ptFst_mk {h : ℕ} (v : Grp σ m h) (y : Pt σ m h) : ptFst (ptMk v y) = v := rfl

@[simp] theorem ptSnd_mk {h : ℕ} (v : Grp σ m h) (y : Pt σ m h) : ptSnd (ptMk v y) = y := rfl

theorem ptMk_eta {h : ℕ} (p : Pt σ m (h + 1)) : ptMk (ptFst p) (ptSnd p) = p := rfl

theorem ptMk_inj {h : ℕ} {v v' : Grp σ m h} {y y' : Pt σ m h} :
    ptMk v y = ptMk v' y' ↔ v = v' ∧ y = y' := by
  constructor
  · intro he
    exact ⟨congrArg ptFst he, congrArg ptSnd he⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem exists_ptMk {h : ℕ} (p : Pt σ m (h + 1)) : ∃ v y, p = ptMk v y :=
  ⟨ptFst p, ptSnd p, (ptMk_eta p).symm⟩

theorem recd_mk_self (T : Finset (Rec k m)) {h : ℕ} (v : Grp σ m h) (y c : Pt σ m h) :
    recd σ T (h + 1) (ptMk v y) (ptMk v c) = recd σ T h y c :=
  recd_succ_self T h v y c

theorem recd_mk_copy {T : Finset (Rec k m)} {h : ℕ} {v B : Grp σ m h} (y c : Pt σ m h) {x : Pt σ m h}
    {g : Fin m} (hr : role v B = some (some (x, g))) :
    recd σ T (h + 1) (ptMk v y) (ptMk B c) = ext T (recd σ T h x c) h g :=
  recd_succ_of_role_copy y c hr

theorem recd_mk_of_ne {T : Finset (Rec k m)} {h : ℕ} {v B : Grp σ m h} (y y' c : Pt σ m h)
    (hB : B ≠ v) :
    recd σ T (h + 1) (ptMk v y) (ptMk B c) = recd σ T (h + 1) (ptMk v y') (ptMk B c) :=
  recd_succ_of_ne y y' c hB

theorem role_ne_none_of_recd_mk {T : Finset (Rec k m)} {h : ℕ} {v B : Grp σ m h} {y c : Pt σ m h}
    (hne : recd σ T (h + 1) (ptMk v y) (ptMk B c) ≠ none) : role v B ≠ none :=
  role_ne_none_of_recd hne

theorem recd_zero_self (T : Finset (Rec k m)) (r : Pt σ m 0) : recd σ T 0 r r = some Rec.emp := by
  rw [recd_zero]
  exact if_pos rfl

theorem recd_zero_of_ne (T : Finset (Rec k m)) {r c : Pt σ m 0} (hne : r ≠ c) :
    recd σ T 0 r c = none := by
  rw [recd_zero]
  exact if_neg hne

/-- Every copy is nonzero: the seed one survives its first copy. -/
theorem exists_copy_ne_none {T : Finset (Rec k m)} (hT : IsRecTree T) {h : ℕ} (hk : h < k)
    (x : Pt σ m h) (g : Fin m) : ∃ c : Pt σ m h, ext T (recd σ T h x c) h g ≠ none := by
  obtain ⟨c, hc⟩ := exists_recd_emp T h x
  refine ⟨c, ?_⟩
  rw [hc, ext_some_of_mem (hT.snoc_emp_mem hk g)]
  simp

theorem exists_other : ∀ {h : ℕ} (x : Pt σ m h), ∃ y, y ≠ x
  | 0, x => by
    let a : Pt σ m 0 := (⟨0, σ.pos⟩ : Fin σ.B)
    let b : Pt σ m 0 := (⟨1, σ.two_le⟩ : Fin σ.B)
    have hne : a ≠ b := fun he => Nat.zero_ne_one (congrArg Fin.val
      (show (a : Fin σ.B) = b from he))
    by_cases h : a = x
    · exact ⟨b, h ▸ hne.symm⟩
    · exact ⟨a, h⟩
  | _ + 1, (v, x) => by
    obtain ⟨z, hz⟩ := exists_other x
    exact ⟨ptMk v z, fun he => hz (congrArg ptSnd he)⟩

/-- Every row of `X_h` has an all-positive teaching set with at most `h + 1` examples. -/
theorem exists_pos_teaching {T : Finset (Rec k m)} (hT : IsRecTree T) (hE : ExtHyp T) :
    ∀ (h : ℕ), h ≤ k → ∀ r : Pt σ m h,
      ∃ S : Finset (Pt σ m h), S.card ≤ h + 1 ∧ S.Nonempty ∧ (∀ c ∈ S, recd σ T h r c ≠ none) ∧
        ∀ r' : Pt σ m h, (∀ c ∈ S, recd σ T h r' c ≠ none) → r' = r := by
  intro h
  induction h with
  | zero =>
    intro _ r
    refine ⟨{r}, by simp, singleton_nonempty r, ?_, ?_⟩
    · intro c hc
      rw [mem_singleton] at hc
      subst hc
      rw [recd_zero_self]
      simp
    · intro r' hr'
      have := hr' r (mem_singleton_self r)
      have e : r' = r := by
        by_contra hne
        exact this (recd_zero_of_ne T hne)
      rw [e]
  | succ h ih =>
    intro hk r
    obtain ⟨v, y, rfl⟩ := exists_ptMk r
    obtain ⟨g₀⟩ := hE.exists_version (by omega)
    obtain ⟨S₀, hcard, hne, hpos, hteach⟩ := ih (Nat.le_of_succ_le hk) y
    obtain ⟨z, hz⟩ := exists_other y
    obtain ⟨w, hvw, hl⟩ := exists_neighbor σ v (z, g₀)
    obtain ⟨c₂, hc₂⟩ := exists_copy_ne_none hT hk z g₀
    refine ⟨insert (ptMk w c₂) (S₀.image fun c => ptMk v c), ?_,
      insert_nonempty _ _, ?_, ?_⟩
    · have h1 := card_insert_le (ptMk w c₂)
        (S₀.image fun c => ptMk v c)
      have h2 : (S₀.image fun c => ptMk v c).card ≤ S₀.card := card_image_le
      omega
    · intro p hp
      rw [mem_insert, mem_image] at hp
      rcases hp with rfl | ⟨c, hc, rfl⟩
      · rw [recd_mk_copy y c₂ (role_of_line hl hvw)]
        exact hc₂
      · rw [recd_mk_self]
        exact hpos c hc
    · intro r' hr'
      obtain ⟨v', y', rfl⟩ := exists_ptMk r'
      obtain ⟨c₀, hc₀⟩ := hne
      have h1 := hr' (ptMk v c₀) (mem_insert_of_mem (mem_image_of_mem _ hc₀))
      have h2 := hr' (ptMk w c₂) (mem_insert_self _ _)
      have hv : v = v' := by
        by_contra hn
        have hl' := line_of_common hl hvw (active_symm (role_ne_none_of_recd_mk h1))
          (active_symm (role_ne_none_of_recd_mk h2))
        -- Any other center on this line would put a copy of z in block v.
        apply hz
        apply hteach
        intro c hc
        have hcopy := hr' (ptMk v c) (mem_insert_of_mem (mem_image_of_mem _ hc))
        rw [recd_mk_copy y' c (role_of_line hl'.symm (Ne.symm hn))] at hcopy
        exact ne_none_of_ext_ne_none hcopy
      subst hv
      apply congrArg (ptMk v)
      apply hteach
      intro c hc
      have := hr' (ptMk v c) (mem_insert_of_mem (mem_image_of_mem _ hc))
      rwa [recd_mk_self] at this

theorem concept_inj {T : Finset (Rec k m)} (hT : IsRecTree T) (hE : ExtHyp T) {h : ℕ}
    (hk : h ≤ k) : Function.Injective (concept σ T h) := by
  intro r' r he
  obtain ⟨S, _, _, hpos, hteach⟩ := exists_pos_teaching hT hE h hk r
  apply hteach
  intro c hc
  rw [← mem_concept, he, mem_concept]
  exact hpos c hc

/-- At every level a permitted rival can replace the center in each
version. At the seed some permitted rival remains. -/
def Available : (h : ℕ) → Pt σ m h → (Pt σ m h → Prop) → Prop
  | 0, _, A => ∃ r', A r'
  | h + 1, (v, y), A =>
    Available h y (fun y' => A (ptMk v y')) ∧
    ∀ g : Fin m, ∃ w, role w v = some (some (y, g)) ∧ A (ptMk w y)

theorem available_all : ∀ (h : ℕ) (r : Pt σ m h) (A : Pt σ m h → Prop),
    (∀ x, x ≠ r → A x) → Available h r A
  | 0, r, A, ha => by
    obtain ⟨x, hx⟩ := exists_other r
    exact ⟨x, ha x hx⟩
  | h + 1, (v, y), A, ha => by
    constructor
    · apply available_all
      exact fun z hz => ha _ (fun he => hz (congrArg ptSnd he))
    · intro g
      obtain ⟨w, hne, hl⟩ := exists_neighbor σ v (y, g)
      exact ⟨w, role_of_line hl.symm hne.symm, ha _ (fun he => hne (congrArg ptFst he).symm)⟩

/-- Tests distinguish the given row from every eligible rival. -/
def Separates (T : Finset (Rec k m)) (h : ℕ) (r : Pt σ m h) (A : Pt σ m h → Prop)
    (S : Finset (Pt σ m h)) : Prop :=
  ∀ r', A r' → (∀ c ∈ S, (recd σ T h r' c ≠ none ↔ recd σ T h r c ≠ none)) → False

theorem htO_recd_le {T : Finset (Rec k m)} (hT : IsRecTree T) {h : ℕ} (hk : h ≤ k)
    (r c : Pt σ m h) : htO (recd σ T h r c) ≤ h := by
  rcases hr : recd σ T h r c with _ | w
  · simp [htO]
  · simpa [htO] using (recd_mem hT hk hr).2

/-- The inductive step of the lower bound (the chain inequality (2.5) together with the
extension argument). -/
theorem lower_step {T : Finset (Rec k m)} (hT : IsRecTree T) (hE : ExtHyp T) {h : ℕ} (hk : h < k)
    (v : Grp σ m h) (y₀ : Pt σ m h) (A : Pt σ m (h + 1) → Prop)
    (hrep : ∀ g : Fin m, ∃ w, role w v = some (some (y₀, g)) ∧ A (ptMk w y₀))
    (ih : ∀ S, Separates T h y₀ (fun y' => A (ptMk v y')) S → ∀ i : ℕ, 1 ≤ i → i ≤ h + 1 →
      (S.filter fun c => i ≤ htO (recd σ T h y₀ c)).card + i ≤ S.card)
    (S : Finset (Pt σ m (h + 1)))
    (hS : Separates T (h + 1) (ptMk v y₀) A S) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ h + 2) :
    (S.filter fun p => i ≤ htO (recd σ T (h + 1) (ptMk v y₀) p)).card + i ≤ S.card := by
  classical
  -- the examples inside and outside the data block
  have hcard12 : (S.filter fun p => ptFst p = v).card + (S.filter fun p => ¬ ptFst p = v).card =
      S.card := card_filter_add_card_filter_not _
  obtain ⟨Sv, hSvdef⟩ : ∃ Sv : Finset (Pt σ m h),
      Sv = (S.filter fun p => ptFst p = v).image ptSnd := ⟨_, rfl⟩
  have hcardv : Sv.card = (S.filter fun p => ptFst p = v).card := by
    rw [hSvdef]
    apply card_image_of_injOn
    intro p hp q hq hpq
    rw [mem_coe, mem_filter] at hp hq
    rw [← ptMk_eta p, ← ptMk_eta q, hp.2, hq.2, hpq]
  have hmemSv : ∀ c, c ∈ Sv ↔ ptMk v c ∈ S := by
    intro c
    rw [hSvdef]
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨p, ⟨hp, hB⟩, rfl⟩
      rw [← hB, ptMk_eta]
      exact hp
    · intro hc
      exact ⟨ptMk v c, ⟨hc, rfl⟩, rfl⟩
  -- the examples in the data block teach the data
  have hteach : Separates T h y₀ (fun y' => A (ptMk v y')) Sv := by
    intro y₀' hy₀' hy'
    apply hS (ptMk v y₀') hy₀'
    intro p hp
    obtain ⟨B, c, rfl⟩ := exists_ptMk p
    by_cases hB : B = v
    · subst hB
      rw [recd_mk_self, recd_mk_self]
      exact hy' c ((hmemSv c).2 hp)
    · rw [recd_mk_of_ne y₀' y₀ c hB]
  -- the chain inequality for `i ≤ h + 1`
  have hcount : ∀ i, 1 ≤ i → i ≤ h + 1 →
      (S.filter fun p => i ≤ htO (recd σ T (h + 1) (ptMk v y₀) p)).card + i ≤ S.card := by
    intro i hi1 hi2
    have hsub : (S.filter fun p => i ≤ htO (recd σ T (h + 1) (ptMk v y₀) p)) ⊆
        ((Sv.filter fun c => i ≤ htO (recd σ T h y₀ c)).image fun c => ptMk v c)
          ∪ (S.filter fun p => ¬ ptFst p = v) := by
      intro p hp
      obtain ⟨B, c, rfl⟩ := exists_ptMk p
      rw [mem_filter] at hp
      rw [mem_union]
      by_cases hB : B = v
      · left
        subst hB
        rw [mem_image]
        refine ⟨c, ?_, rfl⟩
        rw [mem_filter]
        refine ⟨(hmemSv c).2 hp.1, ?_⟩
        have := hp.2
        rwa [recd_mk_self] at this
      · right
        rw [mem_filter]
        exact ⟨hp.1, hB⟩
    have h1 := card_le_card hsub
    have h2 := card_union_le
      ((Sv.filter fun c => i ≤ htO (recd σ T h y₀ c)).image fun c => ptMk v c)
      (S.filter fun p => ¬ ptFst p = v)
    have h3 : ((Sv.filter fun c => i ≤ htO (recd σ T h y₀ c)).image fun c => ptMk v c).card ≤
        (Sv.filter fun c => i ≤ htO (recd σ T h y₀ c)).card := card_image_le
    have h4 := ih Sv hteach i hi1 hi2
    omega
  rcases Nat.lt_or_ge i (h + 2) with hlt | hge
  · exact hcount i hi1 (by omega)
  · have hi : i = h + 2 := by omega
    subst hi
    have hfilter :
        (S.filter fun p => h + 2 ≤ htO (recd σ T (h + 1) (ptMk v y₀) p)) = ∅ := by
      apply filter_eq_empty_iff.2
      intro p _ hp
      have := htO_recd_le hT (show h + 1 ≤ k from hk) (ptMk v y₀) p
      omega
    rw [hfilter, card_empty, zero_add]
    by_contra hlt
    -- now `|S| ≤ h + 1`, so `S` lies in the data block and has exactly `h + 1` elements
    have h5 := ih Sv hteach (h + 1) (by omega) le_rfl
    have hSv_card : Sv.card = h + 1 := by omega
    have hS₂_empty : (S.filter fun p => ¬ ptFst p = v) = ∅ := by
      rw [← card_eq_zero]
      omega
    have hall : ∀ p ∈ S, ptFst p = v := by
      intro p hp
      by_contra hne
      have : p ∈ (S.filter fun p => ¬ ptFst p = v) := by
        rw [mem_filter]
        exact ⟨hp, hne⟩
      rw [hS₂_empty] at this
      exact absurd this (notMem_empty _)
    -- the nonempty records of the positive examples
    obtain ⟨F, hFdef⟩ : ∃ F : Finset (Rec k m), F =
        (Sv.filter fun c => 1 ≤ htO (recd σ T h y₀ c)).image
          (fun c => (recd σ T h y₀ c).getD Rec.emp) := ⟨_, rfl⟩
    have hmemF : ∀ w, w ∈ F → ∃ c ∈ Sv, recd σ T h y₀ c = some w ∧ 1 ≤ Rec.ht w := by
      intro w hw
      rw [hFdef, mem_image] at hw
      obtain ⟨c, hc, hcw⟩ := hw
      rw [mem_filter] at hc
      rcases hr : recd σ T h y₀ c with _ | w'
      · rw [hr] at hc
        simp [htO] at hc
      · rw [hr] at hc hcw
        simp only [Option.getD_some] at hcw
        subst hcw
        exact ⟨c, hc.1, hr, by simpa [htO] using hc.2⟩
    have hFmem : ∀ c ∈ Sv, ∀ w, recd σ T h y₀ c = some w → w ≠ Rec.emp → w ∈ F := by
      intro c hc w hr hne
      rw [hFdef, mem_image]
      refine ⟨c, mem_filter.2 ⟨hc, ?_⟩, by rw [hr]; rfl⟩
      rw [hr]
      exact Rec.ht_pos hne
    have hFT : F ⊆ T := fun w hw => by
      obtain ⟨c, _, hr, _⟩ := hmemF w hw
      exact (recd_mem hT (Nat.le_of_lt hk) hr).1
    have hFne : ∀ w ∈ F, w ≠ Rec.emp ∧ Rec.ht w ≤ h := fun w hw => by
      obtain ⟨c, _, hr, h1⟩ := hmemF w hw
      refine ⟨?_, (recd_mem hT (Nat.le_of_lt hk) hr).2⟩
      rintro rfl
      simp at h1
    have hFcount : ∀ t : ℕ, (F.filter fun w => h + 1 - Rec.ht w ≤ t).card ≤ t := by
      intro t
      rcases Nat.lt_or_ge h t with hlt' | hle
      · calc (F.filter fun w => h + 1 - Rec.ht w ≤ t).card ≤ F.card := card_filter_le _ _
          _ ≤ (Sv.filter fun c => 1 ≤ htO (recd σ T h y₀ c)).card := by
            rw [hFdef]; exact card_image_le
          _ ≤ Sv.card := card_filter_le _ _
          _ ≤ t := by omega
      · have hsub : (F.filter fun w => h + 1 - Rec.ht w ≤ t) ⊆
            (Sv.filter fun c => h + 1 - t ≤ htO (recd σ T h y₀ c)).image
              (fun c => (recd σ T h y₀ c).getD Rec.emp) := by
          intro w hw
          rw [mem_filter] at hw
          obtain ⟨c, hc, hr, h1⟩ := hmemF w hw.1
          rw [mem_image]
          refine ⟨c, mem_filter.2 ⟨hc, ?_⟩, by rw [hr]; rfl⟩
          rw [hr]
          have := hw.2
          simp only [htO, Option.elim_some]
          omega
        have h6 := ih Sv hteach (h + 1 - t) (by omega) (by omega)
        have h7 := card_le_card hsub
        have h8 : ((Sv.filter fun c => h + 1 - t ≤ htO (recd σ T h y₀ c)).image
            (fun c => (recd σ T h y₀ c).getD Rec.emp)).card ≤
            (Sv.filter fun c => h + 1 - t ≤ htO (recd σ T h y₀ c)).card := card_image_le
        omega
    obtain ⟨g, hg⟩ := hE h hk F hFT hFne hFcount
    obtain ⟨w, hrole, hw⟩ := hrep g
    apply hS (ptMk w y₀) hw
    intro p hp
    obtain ⟨B, c, rfl⟩ := exists_ptMk p
    have hB : B = v := hall _ hp
    subst hB
    rw [recd_mk_copy y₀ c hrole, recd_mk_self]
    constructor
    · exact ne_none_of_ext_ne_none
    · intro hne
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hne
      rw [hw]
      by_cases hwe : w = Rec.emp
      · subst hwe
        rw [ext_some_of_mem (hT.snoc_emp_mem hk g)]
        simp
      · rw [ext_some_of_mem (hg w (hFmem c ((hmemSv c).2 hp) w hw hwe))]
        simp

/-- The chain inequality: if `S` separates the row `y` from available rivals then, for `1 ≤ i ≤ h + 1`, at least
`i` examples of `S` are not ones with a record of height `≥ i`.  For `i = h + 1` this is the lower
bound `|S| ≥ h + 1`. -/
theorem lower_aux {T : Finset (Rec k m)} (hT : IsRecTree T) (hE : ExtHyp T) :
    ∀ (h : ℕ), h ≤ k → ∀ (y : Pt σ m h) (A : Pt σ m h → Prop), Available h y A →
      ∀ S, Separates T h y A S →
      ∀ i : ℕ, 1 ≤ i → i ≤ h + 1 →
        (S.filter fun c => i ≤ htO (recd σ T h y c)).card + i ≤ S.card := by
  intro h
  induction h with
  | zero =>
    intro _ y A ha S hS i hi1 hi2
    have hi : i = 1 := by omega
    subst hi
    have hfilter : (S.filter fun c => 1 ≤ htO (recd σ T 0 y c)) = ∅ := by
      apply filter_eq_empty_iff.2
      intro c _ hc
      have := htO_recd_le hT (Nat.zero_le k) y c
      omega
    rw [hfilter, card_empty, zero_add, Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
    rintro rfl
    obtain ⟨z, hz⟩ := ha
    exact hS z hz (by simp)
  | succ h ih =>
    intro hk y A ha S hS i hi1 hi2
    obtain ⟨v, y₀, rfl⟩ := exists_ptMk y
    rw [ptMk, Available] at ha
    exact lower_step hT hE hk v y₀ A ha.2
      (ih (Nat.le_of_succ_le hk) y₀ _ ha.1) S hS i hi1 hi2

/-- The full teaching cost persists in any subclass containing the specified
eligible replacements. -/
theorem teaching_of_available {T : Finset (Rec k m)} (hT : IsRecTree T) (hE : ExtHyp T)
    {h : ℕ} (hk : h ≤ k) (r : Pt σ m h) (A : Pt σ m h → Prop) (ha : Available h r A)
    {C : Finset (Finset (Pt σ m h))} (hC : C ⊆ cls σ T h)
    (hA : ∀ x, A x → concept σ T h x ∈ C ∧ x ≠ r) :
    teachingDim C (concept σ T h r) = h + 1 := by
  apply teachingDim_eq
  · obtain ⟨S, hcard, _, hpos, hteach⟩ := exists_pos_teaching hT hE h hk r
    refine ⟨S, ?_, hcard⟩
    intro x hx hagree
    obtain ⟨r', rfl⟩ := mem_cls.1 (hC hx)
    apply congrArg (concept σ T h)
    apply hteach
    intro c hc
    exact mem_concept.1 ((inter_eq_inter_iff.1 hagree c hc).2 (mem_concept.2 (hpos c hc)))
  · intro S hS
    have hsep : Separates T h r A S := by
      intro r' hr' hagree
      apply (hA _ hr').2
      apply concept_inj hT hE hk
      apply hS _ (hA _ hr').1
      apply inter_eq_inter_iff.2
      intro c hc
      rw [mem_concept, mem_concept]
      exact hagree c hc
    have := lower_aux hT hE h hk r A ha S hsep (h + 1) (by omega) le_rfl
    omega

theorem teachingDim_cls {T : Finset (Rec k m)} (hT : IsRecTree T) (hE : ExtHyp T)
    {h : ℕ} (hk : h ≤ k) {x : Finset (Pt σ m h)} (hx : x ∈ cls σ T h) :
    teachingDim (cls σ T h) x = h + 1 := by
  obtain ⟨r, rfl⟩ := mem_cls.1 hx
  exact teaching_of_available hT hE hk r (fun x => x ≠ r)
    (available_all h r _ fun _ he => he) Subset.rfl fun x he => ⟨mem_cls.2 ⟨x, rfl⟩, he⟩

end MutualTests
