import NearQuadraticTeaching.Construction

/-!
# Section 2: forcing one more example

Under the extension hypothesis `ExtHyp`, every row of `X_h` has teaching dimension exactly `h + 1`
(Proposition 2.2).
-/

open Finset

namespace NQT

variable {k m : ℕ}

/-! ### Teaching sets in terms of the entries -/

/-- Internal form of "`S` is a teaching set for the row `r`": every row agreeing with `r` on `S`
has the same concept as `r`. -/
def Teaches (T : Finset (Rec k m)) (h : ℕ) (r : Pt m h) (S : Finset (Pt m h)) : Prop :=
  ∀ r' : Pt m h, (∀ c ∈ S, (recd T h r' c ≠ none ↔ recd T h r c ≠ none)) →
    concept T h r' = concept T h r

theorem inter_eq_inter_iff {α : Type*} [DecidableEq α] {x y S : Finset α} :
    y ∩ S = x ∩ S ↔ ∀ c ∈ S, (c ∈ y ↔ c ∈ x) := by
  constructor
  · intro h c hc
    have := Finset.ext_iff.1 h c
    simp only [mem_inter, hc, and_true] at this
    exact this
  · intro h
    ext c
    simp only [mem_inter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(h c h2).1 h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(h c h2).2 h1, h2⟩

theorem isTeachingSet_iff {T : Finset (Rec k m)} {h : ℕ} {r : Pt m h} {S : Finset (Pt m h)} :
    IsTeachingSet (cls T h) (concept T h r) S ↔ Teaches T h r S := by
  unfold IsTeachingSet Teaches
  constructor
  · intro H r' hr'
    apply H _ (mem_cls.2 ⟨r', rfl⟩)
    rw [inter_eq_inter_iff]
    intro c hc
    rw [mem_concept, mem_concept]
    exact hr' c hc
  · intro H y hy hyS
    obtain ⟨r', rfl⟩ := mem_cls.1 hy
    apply H
    intro c hc
    rw [← mem_concept, ← mem_concept]
    exact inter_eq_inter_iff.1 hyS c hc

/-! ### Points of level `h + 1` as pairs

`Pt m (h + 1)` unfolds to `Grp m h × Pt m h` only up to definitional unfolding, which confuses
rewriting.  We therefore use an explicit constructor and explicit projections. -/

/-- The point of level `h + 1` with first component `v` and second component `y`. -/
def ptMk {h : ℕ} (v : Grp m h) (y : Pt m h) : Pt m (h + 1) := (v, y)

/-- The first component (center of a row, block of a coordinate). -/
def ptFst {h : ℕ} (p : Pt m (h + 1)) : Grp m h := Prod.fst (α := Grp m h) (β := Pt m h) p

/-- The second component (data of a row, position of a coordinate inside its block). -/
def ptSnd {h : ℕ} (p : Pt m (h + 1)) : Pt m h := Prod.snd (α := Grp m h) (β := Pt m h) p

@[simp] theorem ptFst_mk {h : ℕ} (v : Grp m h) (y : Pt m h) : ptFst (ptMk v y) = v := rfl

@[simp] theorem ptSnd_mk {h : ℕ} (v : Grp m h) (y : Pt m h) : ptSnd (ptMk v y) = y := rfl

theorem ptMk_eta {h : ℕ} (p : Pt m (h + 1)) : ptMk (ptFst p) (ptSnd p) = p := rfl

theorem ptMk_inj {h : ℕ} {v v' : Grp m h} {y y' : Pt m h} :
    ptMk v y = ptMk v' y' ↔ v = v' ∧ y = y' := by
  constructor
  · intro he
    exact ⟨congrArg ptFst he, congrArg ptSnd he⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem exists_ptMk {h : ℕ} (p : Pt m (h + 1)) : ∃ v y, p = ptMk v y :=
  ⟨ptFst p, ptSnd p, (ptMk_eta p).symm⟩

theorem recd_mk_self (T : Finset (Rec k m)) {h : ℕ} (v : Grp m h) (y c : Pt m h) :
    recd T (h + 1) (ptMk v y) (ptMk v c) = recd T h y c :=
  recd_succ_self T h v y c

theorem recd_mk_copy {T : Finset (Rec k m)} {h : ℕ} {v B : Grp m h} (y c : Pt m h) {x : Pt m h}
    {g : Fin m} (hr : role m h v B = some (some (x, g))) :
    recd T (h + 1) (ptMk v y) (ptMk B c) = ext T (recd T h x c) h g :=
  recd_succ_of_role_copy y c hr

theorem recd_mk_of_ne {T : Finset (Rec k m)} {h : ℕ} {v B : Grp m h} (y y' c : Pt m h)
    (hB : B ≠ v) :
    recd T (h + 1) (ptMk v y) (ptMk B c) = recd T (h + 1) (ptMk v y') (ptMk B c) :=
  recd_succ_of_ne y y' c hB

theorem role_ne_none_of_recd_mk {T : Finset (Rec k m)} {h : ℕ} {v B : Grp m h} {y c : Pt m h}
    (hne : recd T (h + 1) (ptMk v y) (ptMk B c) ≠ none) : role m h v B ≠ none :=
  role_ne_none_of_recd hne

theorem recd_zero_self (T : Finset (Rec k m)) (r : Pt m 0) : recd T 0 r r = some Rec.emp := by
  rw [recd_zero]
  exact if_pos rfl

theorem recd_zero_of_ne (T : Finset (Rec k m)) {r c : Pt m 0} (hne : r ≠ c) :
    recd T 0 r c = none := by
  rw [recd_zero]
  exact if_neg hne

theorem exists_ne_zero (y : Pt m 0) : ∃ y' : Pt m 0, y' ≠ y := by
  have : ∀ b : Bool, ∃ b' : Bool, b' ≠ b := fun b => ⟨!b, by cases b <;> simp⟩
  exact this y

/-! ### Structural lemmas -/

/-- The extension hypothesis (with the empty family) provides a version as soon as `k ≥ 1`. -/
theorem ExtHyp.exists_version {T : Finset (Rec k m)} (hE : ExtHyp T) (hk : 0 < k) :
    Nonempty (Fin m) := by
  obtain ⟨g, -⟩ := hE 0 hk ∅ (empty_subset _) (by simp) (by simp)
  exact ⟨g⟩

/-- Every copy is nonzero: the seed one survives its first copy. -/
theorem exists_copy_ne_none {T : Finset (Rec k m)} (hT : IsRecTree T) {h : ℕ} (hk : h < k)
    (x : Pt m h) (g : Fin m) : ∃ c : Pt m h, ext T (recd T h x c) h g ≠ none := by
  obtain ⟨c, hc⟩ := exists_recd_emp T h x
  refine ⟨c, ?_⟩
  rw [hc, ext_some_of_mem (hT.snoc_emp_mem hk g)]
  simp

theorem add_off_some_ne {h : ℕ} (v : Grp m h) (a : Pt m h × Fin m) :
    v + off m h (some a) ≠ v := by
  intro he
  have h0 : off m h (some a) = off m h none := by
    rw [off_none]
    simpa using he
  exact Option.some_ne_none a (off_injective m h h0)

/-- The concept of a row of level `h + 1` determines its center. -/
theorem center_eq_of_concept_eq {T : Finset (Rec k m)} (hT : IsRecTree T) {h : ℕ} (hk : h < k)
    (g₀ : Fin m) {v v' : Grp m h} {y y' : Pt m h}
    (he : concept T (h + 1) (ptMk v y) = concept T (h + 1) (ptMk v' y')) : v = v' := by
  obtain ⟨c₁, hc₁⟩ := exists_recd_emp T h y
  obtain ⟨c₂, hc₂⟩ := exists_copy_ne_none hT hk y g₀
  have h1 : ptMk v c₁ ∈ concept T (h + 1) (ptMk v y) := by
    rw [mem_concept, recd_mk_self, hc₁]
    simp
  have h2 : ptMk (v + off m h (some (y, g₀))) c₂ ∈ concept T (h + 1) (ptMk v y) := by
    rw [mem_concept, recd_mk_copy y c₂ (role_add_off m h v (some (y, g₀)))]
    exact hc₂
  rw [he, mem_concept] at h1 h2
  exact center_unique (add_off_some_ne v (y, g₀)).symm (by simp) (by simp)
    (role_ne_none_of_recd_mk h1) (role_ne_none_of_recd_mk h2)

/-- The concept of a row depends on its data only through the concept of the data. -/
theorem concept_succ_congr {T : Finset (Rec k m)} {h : ℕ} (v : Grp m h) {y y' : Pt m h}
    (he : concept T h y' = concept T h y) :
    concept T (h + 1) (ptMk v y') = concept T (h + 1) (ptMk v y) := by
  ext p
  obtain ⟨B, c, rfl⟩ := exists_ptMk p
  rw [mem_concept, mem_concept]
  by_cases hB : B = v
  · subst hB
    rw [recd_mk_self, recd_mk_self, ← mem_concept, ← mem_concept, he]
  · rw [recd_mk_of_ne y' y c hB]

/-! ### The upper bound -/

/-- Every row of `X_h` has an all-positive teaching set with at most `h + 1` examples. -/
theorem exists_pos_teaching {T : Finset (Rec k m)} (hT : IsRecTree T) (hE : ExtHyp T) :
    ∀ (h : ℕ), h ≤ k → ∀ r : Pt m h,
      ∃ S : Finset (Pt m h), S.card ≤ h + 1 ∧ S.Nonempty ∧ (∀ c ∈ S, recd T h r c ≠ none) ∧
        ∀ r' : Pt m h, (∀ c ∈ S, recd T h r' c ≠ none) → concept T h r' = concept T h r := by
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
    obtain ⟨c₂, hc₂⟩ := exists_copy_ne_none hT hk y g₀
    refine ⟨insert (ptMk (v + off m h (some (y, g₀))) c₂) (S₀.image fun c => ptMk v c), ?_,
      insert_nonempty _ _, ?_, ?_⟩
    · have h1 := card_insert_le (ptMk (v + off m h (some (y, g₀))) c₂)
        (S₀.image fun c => ptMk v c)
      have h2 : (S₀.image fun c => ptMk v c).card ≤ S₀.card := card_image_le
      omega
    · intro p hp
      rw [mem_insert, mem_image] at hp
      rcases hp with rfl | ⟨c, hc, rfl⟩
      · rw [recd_mk_copy y c₂ (role_add_off m h v (some (y, g₀)))]
        exact hc₂
      · rw [recd_mk_self]
        exact hpos c hc
    · intro r' hr'
      obtain ⟨v', y', rfl⟩ := exists_ptMk r'
      obtain ⟨c₀, hc₀⟩ := hne
      have h1 := hr' (ptMk v c₀) (mem_insert_of_mem (mem_image_of_mem _ hc₀))
      have h2 := hr' (ptMk (v + off m h (some (y, g₀))) c₂) (mem_insert_self _ _)
      have hv : v = v' := center_unique (add_off_some_ne v (y, g₀)).symm (by simp) (by simp)
        (role_ne_none_of_recd_mk h1) (role_ne_none_of_recd_mk h2)
      subst hv
      apply concept_succ_congr
      apply hteach
      intro c hc
      have := hr' (ptMk v c) (mem_insert_of_mem (mem_image_of_mem _ hc))
      rwa [recd_mk_self] at this

/-! ### The lower bound -/

/-- The height of the record of an entry (and `0` for a zero entry). -/
def htO (o : Option (Rec k m)) : ℕ := o.elim 0 Rec.ht

theorem htO_recd_le {T : Finset (Rec k m)} (hT : IsRecTree T) {h : ℕ} (hk : h ≤ k)
    (r c : Pt m h) : htO (recd T h r c) ≤ h := by
  rcases hr : recd T h r c with _ | w
  · simp [htO]
  · simpa [htO] using (recd_mem hT hk hr).2

theorem not_teaches_zero_empty (T : Finset (Rec k m)) (y : Pt m 0) : ¬ Teaches T 0 y ∅ := by
  intro hS
  obtain ⟨y', hne⟩ := exists_ne_zero y
  have := hS y' (by simp)
  have hy : y ∈ concept T 0 y := by
    rw [mem_concept, recd_zero_self]
    simp
  rw [← this, mem_concept, recd_zero_of_ne T hne] at hy
  exact hy rfl

/-- The inductive step of the lower bound (the chain inequality (2.5) together with the
extension argument). -/
theorem lower_step {T : Finset (Rec k m)} (hT : IsRecTree T) (hE : ExtHyp T) {h : ℕ} (hk : h < k)
    (ih : ∀ (y : Pt m h) (S : Finset (Pt m h)), Teaches T h y S → ∀ i : ℕ, 1 ≤ i → i ≤ h + 1 →
      (S.filter fun c => i ≤ htO (recd T h y c)).card + i ≤ S.card)
    (v : Grp m h) (y₀ : Pt m h) (S : Finset (Pt m (h + 1)))
    (hS : Teaches T (h + 1) (ptMk v y₀) S) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ h + 2) :
    (S.filter fun p => i ≤ htO (recd T (h + 1) (ptMk v y₀) p)).card + i ≤ S.card := by
  classical
  -- the examples inside and outside the data block
  have hcard12 : (S.filter fun p => ptFst p = v).card + (S.filter fun p => ¬ ptFst p = v).card =
      S.card := card_filter_add_card_filter_not _
  obtain ⟨Sv, hSvdef⟩ : ∃ Sv : Finset (Pt m h),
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
  have hteach : Teaches T h y₀ Sv := by
    intro y₀' hy'
    have hrow : concept T (h + 1) (ptMk v y₀') = concept T (h + 1) (ptMk v y₀) := by
      apply hS
      intro p hp
      obtain ⟨B, c, rfl⟩ := exists_ptMk p
      by_cases hB : B = v
      · subst hB
        rw [recd_mk_self, recd_mk_self]
        exact hy' c ((hmemSv c).2 hp)
      · rw [recd_mk_of_ne y₀' y₀ c hB]
    ext c
    have := Finset.ext_iff.1 hrow (ptMk v c)
    rw [mem_concept, mem_concept, recd_mk_self, recd_mk_self] at this
    rw [mem_concept, mem_concept]
    exact this
  -- the chain inequality for `i ≤ h + 1`
  have hcount : ∀ i, 1 ≤ i → i ≤ h + 1 →
      (S.filter fun p => i ≤ htO (recd T (h + 1) (ptMk v y₀) p)).card + i ≤ S.card := by
    intro i hi1 hi2
    have hsub : (S.filter fun p => i ≤ htO (recd T (h + 1) (ptMk v y₀) p)) ⊆
        ((Sv.filter fun c => i ≤ htO (recd T h y₀ c)).image fun c => ptMk v c)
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
      ((Sv.filter fun c => i ≤ htO (recd T h y₀ c)).image fun c => ptMk v c)
      (S.filter fun p => ¬ ptFst p = v)
    have h3 : ((Sv.filter fun c => i ≤ htO (recd T h y₀ c)).image fun c => ptMk v c).card ≤
        (Sv.filter fun c => i ≤ htO (recd T h y₀ c)).card := card_image_le
    have h4 := ih y₀ Sv hteach i hi1 hi2
    omega
  rcases Nat.lt_or_ge i (h + 2) with hlt | hge
  · exact hcount i hi1 (by omega)
  · have hi : i = h + 2 := by omega
    subst hi
    have hfilter :
        (S.filter fun p => h + 2 ≤ htO (recd T (h + 1) (ptMk v y₀) p)) = ∅ := by
      apply filter_eq_empty_iff.2
      intro p _ hp
      have := htO_recd_le hT (show h + 1 ≤ k from hk) (ptMk v y₀) p
      omega
    rw [hfilter, card_empty, zero_add]
    by_contra hlt
    -- now `|S| ≤ h + 1`, so `S` lies in the data block and has exactly `h + 1` elements
    have h5 := ih y₀ Sv hteach (h + 1) (by omega) le_rfl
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
        (Sv.filter fun c => 1 ≤ htO (recd T h y₀ c)).image
          (fun c => (recd T h y₀ c).getD Rec.emp) := ⟨_, rfl⟩
    have hmemF : ∀ w, w ∈ F → ∃ c ∈ Sv, recd T h y₀ c = some w ∧ 1 ≤ Rec.ht w := by
      intro w hw
      rw [hFdef, mem_image] at hw
      obtain ⟨c, hc, hcw⟩ := hw
      rw [mem_filter] at hc
      rcases hr : recd T h y₀ c with _ | w'
      · rw [hr] at hc
        simp [htO] at hc
      · rw [hr] at hc hcw
        simp only [Option.getD_some] at hcw
        subst hcw
        exact ⟨c, hc.1, hr, by simpa [htO] using hc.2⟩
    have hFmem : ∀ c ∈ Sv, ∀ w, recd T h y₀ c = some w → w ≠ Rec.emp → w ∈ F := by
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
          _ ≤ (Sv.filter fun c => 1 ≤ htO (recd T h y₀ c)).card := by
            rw [hFdef]; exact card_image_le
          _ ≤ Sv.card := card_filter_le _ _
          _ ≤ t := by omega
      · have hsub : (F.filter fun w => h + 1 - Rec.ht w ≤ t) ⊆
            (Sv.filter fun c => h + 1 - t ≤ htO (recd T h y₀ c)).image
              (fun c => (recd T h y₀ c).getD Rec.emp) := by
          intro w hw
          rw [mem_filter] at hw
          obtain ⟨c, hc, hr, h1⟩ := hmemF w hw.1
          rw [mem_image]
          refine ⟨c, mem_filter.2 ⟨hc, ?_⟩, by rw [hr]; rfl⟩
          rw [hr]
          have := hw.2
          simp only [htO, Option.elim_some]
          omega
        have h6 := ih y₀ Sv hteach (h + 1 - t) (by omega) (by omega)
        have h7 := card_le_card hsub
        have h8 : ((Sv.filter fun c => h + 1 - t ≤ htO (recd T h y₀ c)).image
            (fun c => (recd T h y₀ c).getD Rec.emp)).card ≤
            (Sv.filter fun c => h + 1 - t ≤ htO (recd T h y₀ c)).card := card_image_le
        omega
    obtain ⟨g, hg⟩ := hE h hk F hFT hFne hFcount
    -- the competing row, which puts the copy `C_{h,g}(y₀)` in the block `v`
    have hrole : role m h (v - off m h (some (y₀, g))) v = some (some (y₀, g)) := by
      rw [role_eq_some]
      abel
    have hagree : concept T (h + 1) (ptMk (v - off m h (some (y₀, g))) y₀) =
        concept T (h + 1) (ptMk v y₀) := by
      apply hS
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
    have hcenter := center_eq_of_concept_eq hT hk g hagree
    have hoff : off m h (some (y₀, g)) = off m h none := by
      rw [off_none]
      simpa using hcenter
    exact Option.some_ne_none _ (off_injective m h hoff)

/-- The chain inequality: if `S` teaches the row `y` of `X_h` then, for `1 ≤ i ≤ h + 1`, at least
`i` examples of `S` are not ones with a record of height `≥ i`.  For `i = h + 1` this is the lower
bound `|S| ≥ h + 1`. -/
theorem lower_aux {T : Finset (Rec k m)} (hT : IsRecTree T) (hE : ExtHyp T) :
    ∀ (h : ℕ), h ≤ k → ∀ (y : Pt m h) (S : Finset (Pt m h)), Teaches T h y S →
      ∀ i : ℕ, 1 ≤ i → i ≤ h + 1 →
        (S.filter fun c => i ≤ htO (recd T h y c)).card + i ≤ S.card := by
  intro h
  induction h with
  | zero =>
    intro _ y S hS i hi1 hi2
    have hi : i = 1 := by omega
    subst hi
    have hfilter : (S.filter fun c => 1 ≤ htO (recd T 0 y c)) = ∅ := by
      apply filter_eq_empty_iff.2
      intro c _ hc
      have := htO_recd_le hT (Nat.zero_le k) y c
      omega
    rw [hfilter, card_empty, zero_add, Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
    rintro rfl
    exact not_teaches_zero_empty T y hS
  | succ h ih =>
    intro hk y S hS i hi1 hi2
    obtain ⟨v, y₀, rfl⟩ := exists_ptMk y
    exact lower_step hT hE hk (ih (Nat.le_of_succ_le hk)) v y₀ S hS i hi1 hi2

/-! ### Proposition 2.2 -/

/-- **Proposition 2.2.** If the record tree satisfies the extension hypothesis, then every row of
`X_h` (`h ≤ k`) has teaching dimension exactly `h + 1`. -/
theorem teachingDim_cls {T : Finset (Rec k m)} (hT : IsRecTree T) (hE : ExtHyp T) {h : ℕ}
    (hk : h ≤ k) {x : Finset (Pt m h)} (hx : x ∈ cls T h) :
    teachingDim (cls T h) x = h + 1 := by
  obtain ⟨r, rfl⟩ := mem_cls.1 hx
  apply teachingDim_eq
  · obtain ⟨S, hcard, -, hpos, hteach⟩ := exists_pos_teaching hT hE h hk r
    refine ⟨S, isTeachingSet_iff.2 ?_, hcard⟩
    intro r' hr'
    apply hteach
    intro c hc
    exact (hr' c hc).2 (hpos c hc)
  · intro S hS
    have := lower_aux hT hE h hk r S (isTeachingSet_iff.1 hS) (h + 1) (by omega) le_rfl
    omega

end NQT
