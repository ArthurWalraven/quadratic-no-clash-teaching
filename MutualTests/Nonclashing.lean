import MutualTests.Main

/-!
# Non-clashing teaching

A test assignment is defined only on actual members of the class. A clash
means the two members agree throughout the union of their own tests.
-/

open Finset NQT

namespace MutualTests

variable {α : Type*} [DecidableEq α] {C : Finset (Finset α)} {t r : ℕ} {δ : ℝ}

/-- The clique property stated directly for an assignment on the class. -/
theorem DenseCliques.assignment (h : DenseCliques C t r δ)
    (tests : C → Finset α) (S : Finset C)
    (ht : ∀ x ∈ S, #(tests x) < r) (hs : δ * C.card < (S.card : ℝ)) :
    ∃ D ⊆ S, #D = t + 1 ∧ ∀ x ∈ D, ∀ y ∈ D, y.val ∩ tests x = x.val ∩ tests x := by
  let T (x : Finset α) := if hx : x ∈ C then tests ⟨x, hx⟩ else ∅
  have he (x : C) : T x.val = tests x := by simp [T]
  let A := S.image Subtype.val
  have hc : A.card = S.card := card_image_of_injective _ Subtype.val_injective
  have ha : A ⊆ C := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := mem_image.1 hx
    exact u.property
  have hshort (x) (hx : x ∈ A) : (T x).card < r := by
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    rw [he]
    exact ht u hu
  obtain ⟨D, hD, hd, hpair⟩ := h T A ha hshort (by rwa [hc])
  let E := S.filter fun x => x.val ∈ D
  have hE : E.image Subtype.val = D := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
      exact (mem_filter.1 hu).2
    · intro hx
      obtain ⟨u, hu, rfl⟩ := mem_image.1 (hd x hx)
      exact mem_image.2 ⟨u, mem_filter.2 ⟨hu, hx⟩, rfl⟩
  refine ⟨E, filter_subset _ _, ?_, ?_⟩
  · rw [← card_image_of_injective E Subtype.val_injective, hE, hD]
  intro x hx y hy
  by_cases hxy : x.val = y.val
  · rw [hxy]
  have hp := hpair x.val (mem_filter.1 hx).2 y.val (mem_filter.1 hy).2 hxy
  simpa only [Agrees, he] using hp

theorem DenseCliques.pair (h : DenseCliques C t r δ) (ht : 1 ≤ t)
    (tests : C → Finset α) (S : Finset C)
    (hshort : ∀ x ∈ S, #(tests x) < r) (hs : δ * C.card < (S.card : ℝ)) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      x.val ∩ (tests x ∪ tests y) = y.val ∩ (tests x ∪ tests y) := by
  obtain ⟨D, hd, hc, hp⟩ := h.assignment tests S hshort hs
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < #D by omega)
  refine ⟨x, hd hx, y, hd hy, hxy, ?_⟩
  rw [inter_union_distrib_left, inter_union_distrib_left, hp y hy x hx, hp x hx y hy]

/-- Every distinct pair disagrees on at least one of the tested locations. -/
def NonClashing (tests : C → Finset α) : Prop :=
  ∀ x y, x ≠ y → x.val ∩ (tests x ∪ tests y) ≠ y.val ∩ (tests x ∪ tests y)

/-- Least possible worst-case number of tested locations. -/
noncomputable def nctd (C : Finset (Finset α)) : ℕ :=
  sInf {n | ∃ tests : C → Finset α, NonClashing tests ∧ ∀ x, #(tests x) ≤ n}

theorem DenseCliques.few_short (h : DenseCliques C t r δ) (ht : 1 ≤ t)
    {tests : C → Finset α} (hn : NonClashing tests) :
    (#{x | #(tests x) < r} : ℝ) ≤ δ * C.card := by
  by_contra! hsize
  obtain ⟨x, _, y, _, hxy, he⟩ := h.pair ht tests _
    (fun x hx => (mem_filter.1 hx).2) hsize
  exact hn x y hxy he

theorem DenseCliques.average (h : DenseCliques C t r δ) (ht : 1 ≤ t)
    {tests : C → Finset α} (hn : NonClashing tests) :
    (1 - δ) * C.card * r ≤ ((∑ x, #(tests x) : ℕ) : ℝ) := by
  let L := univ.filter (fun x => ¬ #(tests x) < r)
  have hc : (#{x | #(tests x) < r} : ℝ) + L.card = C.card := by
    have hu := card_filter_add_card_filter_not (s := univ) (fun x => #(tests x) < r)
    rw [card_univ, Fintype.card_coe] at hu
    exact_mod_cast hu
  have hlong : (1 - δ) * C.card ≤ (L.card : ℝ) := by
    linarith [h.few_short ht hn]
  refine (mul_le_mul_of_nonneg_right hlong (Nat.cast_nonneg r)).trans ?_
  have hsum : L.card * r ≤ ∑ x, #(tests x) := by
    calc
      _ = ∑ _ ∈ L, r := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ L, #(tests x) := sum_le_sum fun _ hx => le_of_not_gt (mem_filter.1 hx).2
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  exact_mod_cast hsum

theorem DenseCliques.worst_case (h : DenseCliques C t r δ) (ht : 1 ≤ t)
    (hδ : δ < 1) (hne : C.Nonempty) {tests : C → Finset α} (hn : NonClashing tests) :
    ∃ x, r ≤ #(tests x) := by
  by_contra! hsmall
  have hc : (0 : ℝ) < C.card := by exact_mod_cast hne.card_pos
  have hs : δ * C.card < ((univ : Finset C).card : ℝ) := by
    rw [card_univ, Fintype.card_coe]
    exact (mul_lt_mul_of_pos_right hδ hc).trans_eq (one_mul _)
  obtain ⟨x, _, y, _, hxy, he⟩ := h.pair ht tests univ (fun x _ => hsmall x) hs
  exact hn x y hxy he

variable [Fintype α]

theorem teaching_assignment (hfull : ∀ x ∈ C, teachingDim C x = r) :
    ∃ tests : C → Finset α, NonClashing tests ∧ ∀ x, #(tests x) ≤ r := by
  have hex (x : C) : ∃ U, IsTeachingSet C x.val U ∧ #U = r := by
    have hu : IsTeachingSet C x.val univ := by
      intro y _ he
      simpa using he
    have hn : {n | ∃ U, IsTeachingSet C x.val U ∧ #U = n}.Nonempty := ⟨_, univ, hu, rfl⟩
    rw [← hfull _ x.property]
    exact Nat.sInf_mem hn
  choose T hT hc using hex
  refine ⟨T, ?_, fun x => (hc x).le⟩
  intro x y hxy he
  apply hxy
  apply Subtype.ext
  apply hT y _ x.property
  apply inter_eq_inter_iff.2
  exact fun c hc => inter_eq_inter_iff.1 he c (mem_union_right _ hc)

theorem DenseCliques.nctd_eq (h : DenseCliques C t r δ) (ht : 1 ≤ t)
    (hδ : δ < 1) (hne : C.Nonempty) (hfull : ∀ x ∈ C, teachingDim C x = r) :
    nctd C = r := by
  have hup := teaching_assignment hfull
  refine le_antisymm (Nat.sInf_le hup) ?_
  have hex : {n | ∃ tests : C → Finset α, NonClashing tests ∧ ∀ x, #(tests x) ≤ n}.Nonempty :=
    ⟨r, hup⟩
  obtain ⟨tests, hn, hh⟩ := Nat.sInf_mem hex
  obtain ⟨x, hx⟩ := h.worst_case ht hδ hne hn
  exact hx.trans (hh x)

end MutualTests
