import Mathlib

/-!
# Finite product Bernoulli measures

All probability in the paper lives on a finite cube `ι → Bool` with independent bits, the bit `v`
being one with probability `p v`.  We realise this measure elementarily: the weight of a
configuration `ξ` is `∏ v, (if ξ v then p v else 1 - p v)` and the probability of an event is the
sum of the weights of its elements.
-/

open Finset

namespace NQT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight of the configuration `ξ` under the product measure with marginals `p`. -/
noncomputable def wt (p : ι → ℝ) (ξ : ι → Bool) : ℝ :=
  ∏ v, if ξ v = true then p v else 1 - p v

open Classical in
/-- The probability of the event `E` under the product measure with marginals `p`. -/
noncomputable def prob (p : ι → ℝ) (E : Set (ι → Bool)) : ℝ :=
  ∑ ξ ∈ univ.filter (· ∈ E), wt p ξ

/-- The indicator of a bit. -/
def ind (b : Bool) : ℝ := if b = true then 1 else 0

theorem sum_prod_bool (f : ι → Bool → ℝ) :
    ∑ ξ : ι → Bool, ∏ v, f v (ξ v) = ∏ v, (f v true + f v false) := by
  have := Finset.prod_univ_sum (fun _ : ι => (univ : Finset Bool)) f
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  exact Finset.prod_congr rfl fun v _ => Fintype.sum_bool _

omit [DecidableEq ι] in
theorem wt_nonneg {p : ι → ℝ} (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (ξ : ι → Bool) : 0 ≤ wt p ξ := by
  refine Finset.prod_nonneg fun v _ => ?_
  split_ifs
  · exact (hp v).1
  · linarith [(hp v).2]

theorem prob_eq_sum (p : ι → ℝ) (E : Set (ι → Bool)) [DecidablePred (· ∈ E)] :
    prob p E = ∑ ξ, if ξ ∈ E then wt p ξ else 0 := by
  unfold prob
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  split_ifs <;> rfl

theorem expect_prod_ind (p : ι → ℝ) (I : Finset ι) :
    ∑ ξ : ι → Bool, wt p ξ * ∏ v ∈ I, ind (ξ v) = ∏ v ∈ I, p v := by
  have h1 : ∀ ξ : ι → Bool, wt p ξ * ∏ v ∈ I, ind (ξ v) =
      ∏ v, ((if ξ v = true then p v else 1 - p v) * (if v ∈ I then ind (ξ v) else 1)) := by
    intro ξ
    rw [Finset.prod_mul_distrib, wt]
    congr 1
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  rw [sum_prod_bool (fun v b => (if b = true then p v else 1 - p v) * (if v ∈ I then ind b else 1))]
  rw [← Finset.univ_inter I, ← Finset.prod_ite_mem]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hv : v ∈ I <;> simp [hv, ind]

theorem prob_univ (p : ι → ℝ) : prob p (Set.univ : Set (ι → Bool)) = 1 := by
  classical
  rw [prob_eq_sum]
  have := expect_prod_ind p (∅ : Finset ι)
  simpa using this

theorem prob_nonneg {p : ι → ℝ} (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (E : Set (ι → Bool)) :
    0 ≤ prob p E :=
  Finset.sum_nonneg fun ξ _ => wt_nonneg hp ξ

theorem prob_mono {p : ι → ℝ} (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) {E F : Set (ι → Bool)}
    (h : E ⊆ F) : prob p E ≤ prob p F := by
  classical
  unfold prob
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ξ hξ
    simp only [mem_filter, mem_univ, true_and] at hξ ⊢
    exact h hξ
  · intro ξ _ _
    exact wt_nonneg hp ξ

theorem prob_iUnion_le {p : ι → ℝ} (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) {κ : Type*} (s : Finset κ)
    (E : κ → Set (ι → Bool)) : prob p (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, prob p (E i) := by
  classical
  simp_rw [prob_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ξ _ => ?_
  by_cases hξ : ξ ∈ ⋃ i ∈ s, E i
  · rw [if_pos hξ]
    simp only [Set.mem_iUnion, exists_prop] at hξ
    obtain ⟨i, hi, hξi⟩ := hξ
    calc wt p ξ = if ξ ∈ E i then wt p ξ else 0 := by rw [if_pos hξi]
      _ ≤ ∑ i ∈ s, if ξ ∈ E i then wt p ξ else 0 :=
        Finset.single_le_sum (f := fun i => if ξ ∈ E i then wt p ξ else 0)
          (fun j _ => by split_ifs <;> [exact wt_nonneg hp ξ; exact le_rfl]) hi
  · rw [if_neg hξ]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> [exact wt_nonneg hp ξ; exact le_rfl]

theorem prob_le_one {p : ι → ℝ} (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (E : Set (ι → Bool)) :
    prob p E ≤ 1 :=
  (prob_mono hp (Set.subset_univ E)).trans (prob_univ p).le

/-- The probability that all the bits in `I` equal one. -/
theorem prob_all_true (p : ι → ℝ) (I : Finset ι) :
    prob p {ξ | ∀ v ∈ I, ξ v = true} = ∏ v ∈ I, p v := by
  classical
  rw [prob_eq_sum, ← expect_prod_ind p I]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  by_cases h : ∀ v ∈ I, ξ v = true
  · rw [if_pos (by exact h), Finset.prod_eq_one (fun v hv => by simp [ind, h v hv]), mul_one]
  · rw [if_neg (by exact h)]
    push Not at h
    obtain ⟨v, hv, hξ⟩ := h
    rw [Finset.prod_eq_zero hv (by simp [ind, hξ]), mul_zero]

/-- Independence over disjoint blocks of bits: the probability that every block `I g`, `g ∈ J`,
contains a zero bit. -/
theorem prob_forall_exists_false (p : ι → ℝ) {κ : Type*} (J : Finset κ)
    (I : κ → Finset ι) (hd : (J : Set κ).PairwiseDisjoint I) :
    prob p {ξ | ∀ g ∈ J, ∃ v ∈ I g, ξ v = false} = ∏ g ∈ J, (1 - ∏ v ∈ I g, p v) := by
  classical
  have hind : ∀ ξ : ι → Bool,
      (if ξ ∈ {ξ : ι → Bool | ∀ g ∈ J, ∃ v ∈ I g, ξ v = false} then wt p ξ else 0) =
        wt p ξ * ∏ g ∈ J, (-(∏ v ∈ I g, ind (ξ v)) + 1) := by
    intro ξ
    by_cases h : ∀ g ∈ J, ∃ v ∈ I g, ξ v = false
    · rw [if_pos (by exact h), Finset.prod_eq_one, mul_one]
      intro g hg
      obtain ⟨v, hv, hξ⟩ := h g hg
      rw [Finset.prod_eq_zero hv (by simp [ind, hξ])]
      simp
    · rw [if_neg (by exact h)]
      push Not at h
      obtain ⟨g, hg, hall⟩ := h
      rw [Finset.prod_eq_zero hg, mul_zero]
      rw [Finset.prod_eq_one (fun v hv => by simp [ind, hall v hv])]
      simp
  rw [prob_eq_sum]
  simp_rw [hind, Finset.prod_add, Finset.prod_const_one, mul_one, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrw : ∀ g ∈ J, (1 - ∏ v ∈ I g, p v) = -(∏ v ∈ I g, p v) + 1 := fun g _ => by ring
  rw [Finset.prod_congr rfl hrw, Finset.prod_add]
  simp_rw [Finset.prod_const_one, mul_one]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htd : (t : Set κ).PairwiseDisjoint I :=
    hd.subset (by exact_mod_cast Finset.mem_powerset.1 ht)
  simp_rw [Finset.prod_neg, ← Finset.prod_biUnion htd]
  simp_rw [mul_left_comm (wt p _), ← Finset.mul_sum]
  rw [expect_prod_ind]

theorem exists_not_mem_of_prob_lt_one (p : ι → ℝ) {E : Set (ι → Bool)} (h : prob p E < 1) :
    ∃ ξ, ξ ∉ E := by
  by_contra hne
  push Not at hne
  have : E = Set.univ := Set.eq_univ_of_forall hne
  rw [this, prob_univ] at h
  exact lt_irrefl _ h

end NQT
