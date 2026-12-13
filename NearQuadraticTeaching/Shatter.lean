import NearQuadraticTeaching.Construction

/-!
# Section 3: what one path can see

The VC dimension of `X_h` exceeds that of the answer table by at most two
(the second inequality of Proposition 3.1).

The proof follows the paper's "following a shattered set" argument, organised as an induction on
the level `h` (`good_all`): for a nonempty set `S` of tests that are simultaneously positive in
some row, there are at most two *held* tests `H ⊆ S` and a fixed record `ω c` for every *free*
test `c ∈ S \ H` such that, in every row `r` positive on the held tests, the entry of `r` at each
free test `c` is read off from the answer table: it is `Q_P(ω c)` for a single path word `P`
depending only on `r`.
-/

open Finset

namespace NQT

variable {k m : ℕ}

/-- The entry predicted by the answer table: a one with record `w · P_{> ℓ(w)}` if `Q_P(w) = 1`,
and a zero otherwise. -/
def tableEntry (T : Finset (Rec k m)) (P w : Rec k m) : Option (Rec k m) :=
  if Qent T P w then some (Rec.merge (Rec.ht w) w P) else none

theorem tableEntry_ne_none_iff {T : Finset (Rec k m)} {P w : Rec k m} :
    tableEntry T P w ≠ none ↔ Qent T P w := by
  unfold tableEntry
  split_ifs with hq <;> simp [hq]

/-- Appending a jump `(h, g)` above the height of `w` to the path. -/
theorem Qent_snoc_iff {T : Finset (Rec k m)} (hT : IsRecTree T) {P w : Rec k m} {h : ℕ}
    {g : Fin m} (hw : Rec.ht w ≤ h) (hP : Rec.ht P ≤ h) :
    Qent T (Rec.snoc P h g) w ↔
      Qent T P w ∧ Rec.merge (Rec.ht w) w (Rec.snoc P h g) ∈ T := by
  unfold Qent
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun i hi => ?_, ?_⟩, h2⟩
    · have := h1 i hi
      rw [Rec.snoc_apply, if_neg (by omega)] at this
      exact this
    · have := hT.trunc_mem _ h2 h
      rwa [Rec.truncLt_merge_snoc hw hP] at this
  · rintro ⟨⟨h1, _⟩, h2⟩
    refine ⟨fun i hi => ?_, h2⟩
    rw [Rec.snoc_apply, if_neg (by omega)]
    exact h1 i hi

/-- A copy `C_{h,g}` acts on table entries by appending the jump `(h, g)` to the path. -/
theorem ext_tableEntry {T : Finset (Rec k m)} (hT : IsRecTree T) {P w : Rec k m} {h : ℕ}
    {g : Fin m} (hw : Rec.ht w ≤ h) (hP : Rec.ht P ≤ h) :
    ext T (tableEntry T P w) h g = tableEntry T (Rec.snoc P h g) w := by
  unfold tableEntry
  by_cases hQ : Qent T P w
  · rw [if_pos hQ]
    by_cases hmem : Rec.merge (Rec.ht w) w (Rec.snoc P h g) ∈ T
    · rw [if_pos ((Qent_snoc_iff hT hw hP).2 ⟨hQ, hmem⟩)]
      have : Rec.snoc (Rec.merge (Rec.ht w) w P) h g ∈ T := by
        rw [Rec.snoc_merge hw]; exact hmem
      rw [ext_some_of_mem this, Rec.snoc_merge hw]
    · rw [if_neg (fun hq => hmem ((Qent_snoc_iff hT hw hP).1 hq).2)]
      have : Rec.snoc (Rec.merge (Rec.ht w) w P) h g ∉ T := by
        rw [Rec.snoc_merge hw]; exact hmem
      rw [ext_some_of_not_mem this]
  · rw [if_neg hQ, if_neg (fun hq => hQ ((Qent_snoc_iff hT hw hP).1 hq).1)]
    rfl

/-- A one in a copy block at level `h` carries a record of height `h + 1`. -/
theorem side_record {T : Finset (Rec k m)} (hT : IsRecTree T) {h : ℕ} (hk : h < k)
    {v B : Grp m h} {y c : Pt m h} (hB : B ≠ v) {w : Rec k m}
    (hw : recd T (h + 1) (v, y) (B, c) = some w) :
    w ∈ T ∧ w ≠ Rec.emp ∧ Rec.ht w = h + 1 := by
  rw [recd_succ] at hw
  rcases hr : role m h v B with _ | _ | ⟨x, g⟩
  · rw [hr] at hw; cases hw
  · exact absurd (role_eq_some_none.1 hr) hB
  · rw [hr] at hw
    obtain ⟨w₀, hw₀, hmem, rfl⟩ := ext_eq_some.1 hw
    have := recd_mem hT (Nat.le_of_lt hk) hw₀
    exact ⟨hmem, Rec.snoc_ne_emp hk, Rec.ht_snoc this.2 hk⟩

/-- A record of height `h + 1` is unaffected by a path with all jumps below level `h`. -/
theorem tableEntry_side {T : Finset (Rec k m)} {P w : Rec k m} {h : ℕ} (hwT : w ∈ T)
    (hw : Rec.ht w = h + 1) (hP : Rec.ht P ≤ h) : tableEntry T P w = some w := by
  have hm : Rec.merge (Rec.ht w) w P = w := Rec.merge_of_ht_le le_rfl (by omega)
  have hq : Qent T P w := by
    refine ⟨fun i hi => Rec.eq_none_of_ht_le hP (by omega), ?_⟩
    rw [hm]; exact hwT
  unfold tableEntry
  rw [if_pos hq, hm]

/-- A record of height `h + 1` is killed by a path that jumps at level `h`. -/
theorem tableEntry_side_jump {T : Finset (Rec k m)} {P w : Rec k m} {h : ℕ} {g : Fin m}
    (hk : h < k) (hw : Rec.ht w = h + 1) : tableEntry T (Rec.snoc P h g) w = none := by
  unfold tableEntry
  rw [if_neg]
  rintro ⟨h1, -⟩
  have := h1 ⟨h, hk⟩ (by simp [hw])
  simp at this

/-- The inductive statement: the tests `S` split into at most two held tests `H` and free tests
with fixed records `ω`, such that every row positive on `H` answers the free tests according to
the answer table, along a single path word `P`. -/
def Good (T : Finset (Rec k m)) (h : ℕ) (S : Finset (Pt m h)) : Prop :=
  ∃ H : Finset (Pt m h), H ⊆ S ∧ H.Nonempty ∧ H.card ≤ 2 ∧ ∃ ω : Pt m h → Rec k m,
    (∀ c ∈ S \ H, ω c ∈ T ∧ ω c ≠ Rec.emp ∧ Rec.ht (ω c) ≤ h) ∧
    ∀ r : Pt m h, (∀ c ∈ H, recd T h r c ≠ none) →
      ∃ P : Rec k m, Rec.ht P ≤ h ∧ ∀ c ∈ S \ H, recd T h r c = tableEntry T P (ω c)

/-- Following a child block `B` that contains tests: either all tests lie in `B`, or `B` is the
data block of the row `(v, y)` and the tests left behind lie in its copy blocks. -/
theorem good_step_block {T : Finset (Rec k m)} (hT : IsRecTree T) {h : ℕ} (hk : h < k)
    (IH : ∀ S : Finset (Pt m h), S.Nonempty → ∀ r₀ : Pt m h,
      (∀ c ∈ S, recd T h r₀ c ≠ none) → Good T h S)
    (S : Finset (Pt m (h + 1))) (v : Grp m h) (y : Pt m h)
    (hpos : ∀ p ∈ S, recd T (h + 1) (v, y) p ≠ none)
    (B : Grp m h) (hB : ∃ p ∈ S, p.1 = B) (hrest : ∀ p ∈ S, p.1 ≠ B → B = v) :
    Good T (h + 1) S := by
  classical
  set S' : Finset (Pt m h) := (S.filter (fun p => p.1 = B)).image (fun p => p.2) with hS'
  have hmemS' : ∀ c : Pt m h, c ∈ S' ↔ ((B, c) : Pt m (h + 1)) ∈ S := by
    intro c
    simp only [hS', mem_image, mem_filter]
    constructor
    · rintro ⟨p, ⟨hp, rfl⟩, rfl⟩
      exact hp
    · intro hc
      exact ⟨(B, c), ⟨hc, rfl⟩, rfl⟩
  have hS'ne : S'.Nonempty := by
    obtain ⟨p, hp, rfl⟩ := hB
    exact ⟨p.2, (hmemS' _).2 hp⟩
  have hrole : role m h v B ≠ none := by
    obtain ⟨p, hp, rfl⟩ := hB
    exact role_ne_none_of_recd (B := p.1) (c := p.2) (hpos p hp)
  have hcont : ∃ r₀' : Pt m h, ∀ c ∈ S', recd T h r₀' c ≠ none := by
    rcases hr : role m h v B with _ | _ | ⟨x, g⟩
    · exact absurd hr hrole
    · refine ⟨y, fun c hc => ?_⟩
      have := hpos _ ((hmemS' c).1 hc)
      rwa [recd_succ_of_role_data y c hr] at this
    · refine ⟨x, fun c hc => ?_⟩
      have := hpos _ ((hmemS' c).1 hc)
      rw [recd_succ_of_role_copy y c hr] at this
      exact ne_none_of_ext_ne_none this
  obtain ⟨r₀', hr₀'⟩ := hcont
  obtain ⟨H', hH'S, hH'ne, hH'card, ω', hω', hform'⟩ := IH S' hS'ne r₀' hr₀'
  -- membership in the lifted free set
  have hfree : ∀ c : Pt m h, ((B, c) : Pt m (h + 1)) ∈ S →
      ((B, c) : Pt m (h + 1)) ∉ H'.image (fun c => ((B, c) : Pt m (h + 1))) → c ∈ S' \ H' := by
    intro c hcS hcH
    exact mem_sdiff.2 ⟨(hmemS' c).2 hcS, fun hc => hcH (mem_image_of_mem _ hc)⟩
  refine ⟨H'.image (fun c => ((B, c) : Pt m (h + 1))), ?_, hH'ne.image _,
    card_image_le.trans hH'card,
    fun p => if p.1 = B then ω' p.2 else (recd T (h + 1) (v, y) p).getD Rec.emp, ?_, ?_⟩
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hp
    exact (hmemS' c).1 (hH'S hc)
  · rintro ⟨B₂, c⟩ hp
    obtain ⟨hpS, hpH⟩ := mem_sdiff.1 hp
    by_cases hpB : B₂ = B
    · subst hpB
      obtain ⟨h1, h2, h3⟩ := hω' c (hfree c hpS hpH)
      simp only [if_true]
      exact ⟨h1, h2, h3.trans (Nat.le_succ h)⟩
    · have hBv : B = v := hrest _ hpS hpB
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (hpos _ hpS)
      obtain ⟨h1, h2, h3⟩ := side_record hT hk (by rw [← hBv]; exact hpB) hw
      simp only [if_neg hpB, hw, Option.getD_some]
      exact ⟨h1, h2, h3.le⟩
  · rintro ⟨v', y'⟩ hrpos
    obtain ⟨c₀, hc₀⟩ := hH'ne
    have hact : role m h v' B ≠ none :=
      role_ne_none_of_recd (hrpos _ (mem_image_of_mem _ hc₀))
    rcases hr : role m h v' B with _ | _ | ⟨x', g'⟩
    · exact absurd hr hact
    · -- the followed block is the data block of the new row
      have hy' : ∀ c ∈ H', recd T h y' c ≠ none := fun c hc => by
        have := hrpos _ (mem_image_of_mem _ hc)
        rwa [recd_succ_of_role_data y' c hr] at this
      obtain ⟨P', hP', hf⟩ := hform' y' hy'
      refine ⟨P', hP'.trans (Nat.le_succ h), ?_⟩
      rintro ⟨B₂, c⟩ hp
      obtain ⟨hpS, hpH⟩ := mem_sdiff.1 hp
      by_cases hpB : B₂ = B
      · subst hpB
        simp only [if_true]
        rw [recd_succ_of_role_data y' c hr]
        exact hf c (hfree c hpS hpH)
      · have hBv : B = v := hrest _ hpS hpB
        have hBv' : B = v' := role_eq_some_none.1 hr
        have hvv : v' = v := hBv'.symm.trans hBv
        subst hvv
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (hpos _ hpS)
        have hB₂ : B₂ ≠ v' := by rw [← hBv]; exact hpB
        obtain ⟨h1, h2, h3⟩ := side_record hT hk hB₂ hw
        simp only [if_neg hpB, hw, Option.getD_some]
        rw [tableEntry_side h1 h3 hP', ← hw]
        exact recd_succ_of_ne y' y c hB₂
    · -- the followed block holds a copy in the new row: a jump
      have hx' : ∀ c ∈ H', recd T h x' c ≠ none := fun c hc => by
        have := hrpos _ (mem_image_of_mem _ hc)
        rw [recd_succ_of_role_copy y' c hr] at this
        exact ne_none_of_ext_ne_none this
      obtain ⟨P', hP', hf⟩ := hform' x' hx'
      refine ⟨Rec.snoc P' h g', (Rec.ht_snoc hP' hk).le, ?_⟩
      rintro ⟨B₂, c⟩ hp
      obtain ⟨hpS, hpH⟩ := mem_sdiff.1 hp
      by_cases hpB : B₂ = B
      · subst hpB
        have hc := hfree c hpS hpH
        simp only [if_true]
        rw [recd_succ_of_role_copy y' c hr, hf c hc]
        exact ext_tableEntry hT (hω' c hc).2.2 hP'
      · have hBv : B = v := hrest _ hpS hpB
        subst hBv
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (hpos _ hpS)
        obtain ⟨h1, h2, h3⟩ := side_record hT hk hpB hw
        simp only [if_neg hpB, hw, Option.getD_some]
        rw [tableEntry_side_jump hk h3]
        -- the block `B₂` is inactive for the new center
        apply recd_succ_of_role_none
        by_contra hne
        have hvv : B = v' :=
          center_unique hpB (role_ne_none_of_recd (hpos _ hpS)) (by simp) hne hact
        rw [← hvv, role_self] at hr
        cases hr

/-- Stopping: the tests occupy at least two blocks, none of them the data block.  Two tests in
distinct blocks are held; they force the center (Lemma 2.1). -/
theorem good_step_split {T : Finset (Rec k m)} (hT : IsRecTree T) {h : ℕ} (hk : h < k)
    (S : Finset (Pt m (h + 1))) (v : Grp m h) (y : Pt m h)
    (hpos : ∀ p ∈ S, recd T (h + 1) (v, y) p ≠ none)
    (hv : ∀ p ∈ S, p.1 ≠ v) {p₁ p₂ : Pt m (h + 1)} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S)
    (hne : p₁.1 ≠ p₂.1) : Good T (h + 1) S := by
  classical
  refine ⟨{p₁, p₂}, ?_, ⟨p₁, by simp⟩, card_le_two,
    fun p => (recd T (h + 1) (v, y) p).getD Rec.emp, ?_, ?_⟩
  · intro p hp
    rcases mem_insert.1 hp with rfl | hp
    · exact hp₁
    · rw [mem_singleton.1 hp]; exact hp₂
  · rintro ⟨B₂, c⟩ hp
    obtain ⟨hpS, -⟩ := mem_sdiff.1 hp
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (hpos _ hpS)
    obtain ⟨h1, h2, h3⟩ := side_record hT hk (hv _ hpS) hw
    simp only [hw, Option.getD_some]
    exact ⟨h1, h2, h3.le⟩
  · rintro ⟨v', y'⟩ hrpos
    have a1 : role m h v p₁.1 ≠ none :=
      role_ne_none_of_recd (B := p₁.1) (c := p₁.2) (hpos p₁ hp₁)
    have a2 : role m h v p₂.1 ≠ none :=
      role_ne_none_of_recd (B := p₂.1) (c := p₂.2) (hpos p₂ hp₂)
    have b1 : role m h v' p₁.1 ≠ none :=
      role_ne_none_of_recd (B := p₁.1) (c := p₁.2) (hrpos p₁ (by simp))
    have b2 : role m h v' p₂.1 ≠ none :=
      role_ne_none_of_recd (B := p₂.1) (c := p₂.2) (hrpos p₂ (by simp))
    have hvv : v = v' := center_unique hne a1 a2 b1 b2
    subst hvv
    refine ⟨Rec.emp, by simp, ?_⟩
    rintro ⟨B₂, c⟩ hp
    obtain ⟨hpS, -⟩ := mem_sdiff.1 hp
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (hpos _ hpS)
    have hB₂ : B₂ ≠ v := hv _ hpS
    obtain ⟨h1, h2, h3⟩ := side_record hT hk hB₂ hw
    simp only [hw, Option.getD_some]
    rw [tableEntry_side h1 h3 (by simp), ← hw]
    exact recd_succ_of_ne y' y c hB₂

/-- The inductive claim of Section 3 ("following a shattered set"). -/
theorem good_all {T : Finset (Rec k m)} (hT : IsRecTree T) :
    ∀ h : ℕ, h ≤ k → ∀ S : Finset (Pt m h), S.Nonempty → ∀ r₀ : Pt m h,
      (∀ c ∈ S, recd T h r₀ c ≠ none) → Good T h S
  | 0, _, S, hS, _, _ => by
    refine ⟨S, Subset.rfl, hS, ?_, fun _ => Rec.emp, ?_, ?_⟩
    · calc S.card ≤ Fintype.card (Pt m 0) := card_le_univ S
        _ = 2 := card_Pt m 0
    · intro c hc
      simp at hc
    · intro r _
      exact ⟨Rec.emp, by simp, fun c hc => by simp at hc⟩
  | h + 1, hk, S, hS, (v, y), hpos => by
    classical
    have IH := good_all hT h (Nat.le_of_succ_le hk)
    by_cases hv : ∃ p ∈ S, p.1 = v
    · exact good_step_block hT hk IH S v y hpos v hv (fun p _ _ => rfl)
    · push Not at hv
      obtain ⟨p₁, hp₁⟩ := hS
      by_cases hone : ∀ p ∈ S, p.1 = p₁.1
      · exact good_step_block hT hk IH S v y hpos p₁.1 ⟨p₁, hp₁, rfl⟩
          (fun p hp hne => absurd (hone p hp) hne)
      · push Not at hone
        obtain ⟨p₂, hp₂, hne⟩ := hone
        exact good_step_split hT hk S v y hpos hv hp₁ hp₂ (Ne.symm hne)

/-- **Proposition 3.1** (upper bound): `VCdim(X_h) ≤ VCdim(𝒬) + 2`. -/
theorem vcDim_cls_le {T : Finset (Rec k m)} (hT : IsRecTree T) {h : ℕ} (hk : h ≤ k) :
    (cls (m := m) T h).vcDim ≤ (Qcls T).vcDim + 2 := by
  classical
  show (cls (m := m) T h).shatterer.sup card ≤ _
  refine Finset.sup_le fun S hS => ?_
  rw [mem_shatterer] at hS
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  -- a row positive on all of `S`
  obtain ⟨u, hu, hSu⟩ := hS (Subset.refl S)
  obtain ⟨r₀, rfl⟩ := mem_cls.1 hu
  have hpos : ∀ c ∈ S, recd T h r₀ c ≠ none := fun c hc => by
    have : c ∈ S ∩ concept T h r₀ := by rw [hSu]; exact hc
    exact mem_concept.1 (mem_inter.1 this).2
  obtain ⟨H, hHS, -, hHcard, ω, hω, hform⟩ := good_all hT h hk S hSne r₀ hpos
  -- every labeling of the free tests is realised by a row of the answer table
  have key : ∀ t ⊆ S \ H, ∃ P : Rec k m, ∀ c ∈ S \ H, (Qent T P (ω c) ↔ c ∈ t) := by
    intro t ht
    have htS : t ∪ H ⊆ S := union_subset (ht.trans sdiff_subset) hHS
    obtain ⟨u, hu, hSu⟩ := hS htS
    obtain ⟨r, rfl⟩ := mem_cls.1 hu
    have hrH : ∀ c ∈ H, recd T h r c ≠ none := fun c hc => by
      have : c ∈ S ∩ concept T h r := by rw [hSu]; exact mem_union_right _ hc
      exact mem_concept.1 (mem_inter.1 this).2
    obtain ⟨P, -, hP⟩ := hform r hrH
    refine ⟨P, fun c hc => ?_⟩
    obtain ⟨hcS, hcH⟩ := mem_sdiff.1 hc
    have h1 : c ∈ t ↔ recd T h r c ≠ none := by
      constructor
      · intro hct
        have : c ∈ S ∩ concept T h r := by rw [hSu]; exact mem_union_left _ hct
        exact mem_concept.1 (mem_inter.1 this).2
      · intro hne
        have : c ∈ S ∩ concept T h r := mem_inter.2 ⟨hcS, mem_concept.2 hne⟩
        rw [hSu] at this
        rcases mem_union.1 this with h | h
        · exact h
        · exact absurd h hcH
    rw [h1, hP c hc, tableEntry_ne_none_iff]
  -- distinct free tests have distinct records
  have hinj : Set.InjOn ω (S \ H : Finset (Pt m h)) := by
    intro c hc c' hc' hcc
    by_contra hne
    obtain ⟨P, hP⟩ := key {c} (singleton_subset_iff.2 hc)
    have h1 := (hP c hc).2 (mem_singleton_self c)
    rw [hcc] at h1
    have h2 := (hP c' hc').1 h1
    exact hne (mem_singleton.1 h2).symm
  -- the records of the free tests are shattered by the answer table
  have hsh : (Qcls T).Shatters ((S \ H).image ω) := by
    intro t' ht'
    obtain ⟨P, hP⟩ := key ((S \ H).filter (fun c => ω c ∈ t')) (filter_subset _ _)
    refine ⟨Qrow T P, mem_image_of_mem _ (mem_univ P), ?_⟩
    ext w
    simp only [mem_inter, mem_image, mem_Qrow]
    constructor
    · rintro ⟨⟨c, hc, rfl⟩, -, -, hq⟩
      exact (mem_filter.1 ((hP c hc).1 hq)).2
    · intro hw
      obtain ⟨c, hc, rfl⟩ := mem_image.1 (ht' hw)
      obtain ⟨h1, h2, -⟩ := hω c hc
      exact ⟨⟨c, hc, rfl⟩, h1, h2, (hP c hc).2 (mem_filter.2 ⟨hc, hw⟩)⟩
  have hcard := hsh.card_le_vcDim
  rw [card_image_of_injOn hinj] at hcard
  have := card_le_card_sdiff_add_card (s := S) (t := H)
  omega

end NQT
