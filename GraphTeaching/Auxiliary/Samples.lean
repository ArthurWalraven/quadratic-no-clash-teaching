import MutualTests.Stable

/-!
# Disagreement on partially observed graphs

The decoder acts on realizable labeled messages, and may give any binary
prediction. A Boolean flag selects the graph for ordinary or stable decoding.
-/

open Finset

namespace GraphTeaching.Samples

variable {α : Type*} [DecidableEq α] [Fintype α] {C : Finset (Finset α)}

def full (f : Finset α) : Finset (α × Bool) :=
  univ.image fun i => (i, decide (i ∈ f))

@[simp] theorem mem_full {i : α} {b : Bool} {f : Finset α} :
    (i, b) ∈ full f ↔ decide (i ∈ f) = b := by
  simp [full]

theorem full_injective : Function.Injective (full (α := α)) := by
  intro f g h
  ext i
  have he : (i, true) ∈ full f ↔ (i, true) ∈ full g := by rw [h]
  simpa using he

abbrev Obs (C : Finset (Finset α)) :=
  {S : Finset (α × Bool) // ∃ f ∈ C, S ⊆ full f}

def row (x : C) : Obs C := ⟨full x.val, x.val, x.property, Subset.rfl⟩

theorem row_injective : Function.Injective (row (C := C)) := by
  intro x y he
  exact Subtype.ext (full_injective (congrArg Subtype.val he))

def meet (S R : Obs C) : Obs C :=
  ⟨S.val ∩ R.val, by
    obtain ⟨f, hf, hs⟩ := S.property
    exact ⟨f, hf, inter_subset_left.trans hs⟩⟩

def Fits (h : α → Bool) (S : Obs C) : Prop :=
  ∀ i b, (i,b) ∈ S.val → h i = b

def Conflicts (S R : Obs C) : Prop :=
  ∃ i b c, (i,b) ∈ S.val ∧ (i,c) ∈ R.val ∧ b ≠ c

theorem no_conflict {S R : Obs C} {h : α → Bool} (hs : Fits h S) (hr : Fits h R) :
    ¬ Conflicts S R := by
  rintro ⟨i, b, c, hb, hc, hne⟩
  exact hne ((hs i b hb).symm.trans (hr i c hc))

theorem conflicts_row {x y : C} (h : x ≠ y) : Conflicts (row x) (row y) := by
  by_contra hn
  apply h
  apply Subtype.ext
  ext i
  have him : decide (i ∈ x.val) = decide (i ∈ y.val) :=
    by_contra fun hne => hn ⟨i, _, _, mem_full.mpr rfl, mem_full.mpr rfl, hne⟩
  simpa using him

variable (K : Obs C → Obs C)

def Retains : Prop := ∀ S, (K S).val ⊆ S.val

def Between (S R : Obs C) : Prop :=
  (K S).val ⊆ R.val ∧ R.val ⊆ S.val

def Stable (P : Obs C → α → Bool) : Prop :=
  ∀ S R, Between K S R → P R = P S

def Adj (stable : Bool) (S R : Obs C) : Prop :=
  K S = K R ∨ (stable = true ∧ (Between K S R ∨ Between K R S))

abbrev Connected (stable : Bool) := Relation.EqvGen (Adj K stable)

def Decodes (stable : Bool) (ρ : Obs C → α → Bool) : Prop :=
  (∀ S, Fits (ρ (K S)) S) ∧ (stable = true → Stable K (ρ ∘ K))

theorem same_prediction {stable : Bool} {ρ : Obs C → α → Bool}
    (hd : Decodes K stable ρ) {S R : Obs C} (hc : Connected K stable S R) :
    ρ (K S) = ρ (K R) := by
  induction hc with
  | rel S R hr =>
    rcases hr with h | ⟨hs, h | h⟩
    · rw [h]
    · exact (hd.2 hs S R h).symm
    · exact hd.2 hs R S h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

open Classical in
noncomputable def componentDecoder (stable : Bool) (M : Obs C) (i : α) : Bool :=
  decide (∃ S R : Obs C, K S = M ∧ Connected K stable S R ∧ (i, true) ∈ R.val)

private theorem decoder_iff (stable : Bool) (S : Obs C) (i : α) :
    componentDecoder K stable (K S) i = true ↔
      ∃ R, Connected K stable S R ∧ (i, true) ∈ R.val := by
  classical
  simp only [componentDecoder, decide_eq_true_eq]
  constructor
  · rintro ⟨U, R, he, hu, hi⟩
    exact ⟨R, Relation.EqvGen.trans _ _ _ (.rel _ _ (.inl he.symm)) hu, hi⟩
  · rintro ⟨R, hR, hi⟩
    exact ⟨S, R, rfl, hR, hi⟩

theorem reconstruction_criterion (stable : Bool) :
    (∃ ρ, Decodes K stable ρ) ↔
      ∀ S R, Connected K stable S R → ¬ Conflicts S R := by
  constructor
  · rintro ⟨ρ, hd⟩ S R hc
    exact no_conflict (hd.1 S) (by rw [same_prediction K hd hc]; exact hd.1 R)
  · intro hn
    refine ⟨componentDecoder K stable, ?_, ?_⟩
    · intro S i b hb
      cases b
      · apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨R, hc, hi⟩ := (decoder_iff K stable S i).mp h
        exact hn S R hc ⟨i, false, true, hb, hi, by decide⟩
      · exact (decoder_iff K stable S i).mpr ⟨S, .refl _, hb⟩
    · intro hs S R h
      have hc : Connected K stable S R := .rel _ _ (.inr ⟨hs, .inl h⟩)
      funext i
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply, decoder_iff]
      constructor
      · rintro ⟨V, hv, hi⟩
        exact ⟨V, .trans _ _ _ hc hv, hi⟩
      · rintro ⟨V, hv, hi⟩
        exact ⟨V, .trans _ _ _ (.symm _ _ hc) hv, hi⟩

theorem ordinary_criterion :
    (∃ ρ, Decodes K false ρ) ↔ ∀ S R, K S = K R → ¬ Conflicts S R := by
  rw [reconstruction_criterion]
  constructor
  · exact fun h S R he => h S R (.rel _ _ (.inl he))
  · intro hn S R hc
    apply hn
    induction hc with
    | rel _ _ h => simpa [Adj] using h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def SelectionStable : Prop := ∀ S R, Between K S R → K R = K S

theorem selection_criterion (hk : Retains K) :
    SelectionStable K ↔ ∀ S R, (K S).val ⊆ R.val → (K R).val ⊆ S.val → K S = K R := by
  constructor
  · intro hs S R h₁ h₂
    exact (hs S (meet S R) ⟨subset_inter (hk S) h₁, inter_subset_left⟩).symm.trans
      (hs R (meet S R) ⟨subset_inter h₂ (hk R), inter_subset_right⟩)
  · intro h S R hr
    exact (h S R hr.1 ((hk R).trans hr.2)).symm

def edge (S R : Obs C) : Set (Obs C × α × Bool) :=
  {z | (z.1 = S ∧ z.2 ∈ S.val \ R.val) ∨ (z.1 = R ∧ z.2 ∈ R.val \ S.val)}

def selected : Set (Obs C × α × Bool) := {z | z.2 ∈ (K z.1).val}

theorem stable_transversal (hk : Retains K) {P : Obs C → α → Bool}
    (hf : ∀ S, Fits (P S) S) (hs : Stable K P)
    {S R : Obs C} (h : Conflicts S R) : (selected K ∩ edge S R).Nonempty := by
  by_contra hn
  have a : (K S).val ⊆ R.val := by
    intro x hx
    by_contra hm
    exact hn ⟨(S, x), hx, .inl ⟨rfl, mem_sdiff.mpr ⟨hk S hx, hm⟩⟩⟩
  have b : (K R).val ⊆ S.val := by
    intro x hx
    by_contra hm
    exact hn ⟨(R, x), hx, .inr ⟨rfl, mem_sdiff.mpr ⟨hk R hx, hm⟩⟩⟩
  have e := (hs S (meet S R) ⟨subset_inter (hk S) a, inter_subset_left⟩).symm.trans
    (hs R (meet S R) ⟨subset_inter b (hk R), inter_subset_right⟩)
  exact no_conflict (hf S) (by rw [e]; exact hf R) h

theorem on_full_rows (f x y : C) (i : α) :
    (row f, i, decide (i ∈ f.val)) ∈ edge (row x) (row y) ↔
      (f = x ∨ f = y) ∧ decide (i ∈ x.val) ≠ decide (i ∈ y.val) := by
  simp only [edge, Set.mem_ofPred_eq, row_injective.eq_iff]
  by_cases hx : f = x
  · subst f
    by_cases he : x = y
    · subst y
      simp
    · simp [row, he, mem_full]
      tauto
  · by_cases hy : f = y
    · subst f
      simp [row, hx, mem_full]
    · simp [hx, hy]

def tests (x : C) : Finset α := ((K (row x)).val).image Prod.fst

theorem on_full_nonclashing (hk : Retains K) {P : Obs C → α → Bool}
    (hf : ∀ S, Fits (P S) S) (hs : Stable K P) : MutualTests.NonClashing (tests K) := by
  intro x y hxy he
  obtain ⟨⟨F, i, b⟩, hK, hE⟩ := stable_transversal K hk hf hs (conflicts_row hxy)
  change (i, b) ∈ (K F).val at hK
  have hi : F = row x ∨ F = row y := by
    rcases hE with ⟨h, _⟩ | ⟨h, _⟩
    · exact .inl h
    · exact .inr h
  have hU : i ∈ tests K x ∪ tests K y := by
    rcases hi with h | h <;> subst F
    · exact mem_union_left _ (mem_image.mpr ⟨(i,b), hK, rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(i,b), hK, rfl⟩)
  have hbit : i ∈ x.val ↔ i ∈ y.val := by
    simpa only [mem_inter, hU, and_true] using
      (Iff.of_eq (congrArg (fun S : Finset α => i ∈ S) he))
  have ee : (i,b) ∈ (row x).val ↔ (i,b) ∈ (row y).val := by
    simp only [row, mem_full, hbit]
  rcases hE with ⟨_, h⟩ | ⟨_, h⟩
  · exact (mem_sdiff.mp h).2 (ee.mp (mem_sdiff.mp h).1)
  · exact (mem_sdiff.mp h).2 (ee.mpr (mem_sdiff.mp h).1)

def HasSize (C : Finset (Finset α)) (n : ℕ) : Prop :=
  ∃ (κ : Obs C → Obs C) (ρ : Obs C → α → Bool),
    Retains κ ∧ Decodes κ true ρ ∧ ∀ S, (κ S).val.card ≤ n

noncomputable def ssc (C : Finset (Finset α)) : ℕ := sInf {n | HasSize C n}

theorem identity_scheme (C : Finset (Finset α)) :
    HasSize C (Fintype.card (α × Bool)) := by
  refine ⟨id, fun S i => decide ((i, true) ∈ S.val), fun _ => Subset.rfl,
    ⟨?_, ?_⟩, fun S => card_le_univ _⟩
  · intro S i b hb
    obtain ⟨x, _, hx⟩ := S.property
    cases b
    · simp only [id, decide_eq_false_iff_not]
      intro h
      have h₀ := mem_full.mp (hx hb)
      have h₁ := mem_full.mp (hx h)
      simp_all
    · simpa using hb
  · intro _ S R h
    have e : S = R := Subtype.ext (Subset.antisymm h.1 h.2)
    rw [e]

theorem nctd_le_ssc (C : Finset (Finset α)) : MutualTests.nctd C ≤ ssc C := by
  have h : HasSize C (ssc C) := Nat.sInf_mem (s := {n | HasSize C n})
    ⟨_, identity_scheme C⟩
  obtain ⟨κ, ρ, hk, hd, hc⟩ := h
  exact Nat.sInf_le (s := {n | ∃ T : C → Finset α, MutualTests.NonClashing T ∧
    ∀ x, (T x).card ≤ n}) ⟨tests κ, on_full_nonclashing κ hk
      (P := ρ ∘ κ) hd.1 (hd.2 rfl), fun x => card_image_le.trans (hc (row x))⟩

end GraphTeaching.Samples
