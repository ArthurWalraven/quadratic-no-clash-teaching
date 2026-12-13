import ShortRecords.Table.Threshold

/-!
# Cost of a list meeting the prefix quotas
-/

open Finset Real
open scoped Classical

noncomputable section

namespace ShortRecords.Table

variable {I X J : Type} {q R : ℕ}

lemma pr_independent [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
    (j : J) (P : (J → X) → Prop) (Q : X → Prop)
    (h : ∀ a x, P a → P (Function.update a j x)) :
    pr P * pr Q ≤ pr (fun a => P a ∧ Q (a j)) := by
  rw [pr_redraw j (fun a => P a ∧ Q (a j))]
  unfold pr
  rw [← avg_mul']
  apply avg_le
  intro a
  by_cases ha : P a
  · rw [if_pos ha, one_mul]
    exact pr_le fun x hx => ⟨h a x ha, by simpa using hx⟩
  rw [if_neg ha, zero_mul]
  exact pr_nonneg _

/-- Repeated colors can only increase the chance of success. -/
lemma pr_nested [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J]
    (c : I → J) (s : I → ℕ) (S : Finset I) (P : ℕ → X → Prop)
    (mono : ∀ a b, a ≤ b → ∀ x, P a x → P b x) :
    (∏ i ∈ S, pr (P (s i))) ≤ pr (fun w : J → X => ∀ i ∈ S, P (s i) (w (c i))) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h, prod_empty, pr_one (by simp)]
    obtain ⟨i,hi,hmax⟩ := S.exists_max_image s h
    let A (w : J → X) := ∀ j ∈ S.erase i, P (s j) (w (c j))
    rw [← prod_erase_mul _ _ hi]
    refine (mul_le_mul_of_nonneg_right (ih _ (erase_ssubset hi)) (pr_nonneg _)).trans ?_
    have aux : pr A * pr (P (s i)) ≤ pr (fun w => A w ∧ P (s i) (w (c i))) := by
      by_cases hc : ∃ j ∈ S.erase i, c j = c i
      · obtain ⟨j,hj,he⟩ := hc
        refine (mul_le_of_le_one_right (pr_nonneg A) (pr_le_one _)).trans (pr_le ?_)
        intro w hw
        exact ⟨hw,mono _ _ (hmax _ (mem_erase.mp hj).2) _ (he ▸ hw j hj)⟩
      refine pr_independent _ _ _ ?_
      intro w x hw j hj
      have hne : c j ≠ c i := fun e => hc ⟨j,hj,e⟩
      rw [Function.update_of_ne hne]
      exact hw j hj
    refine aux.trans (pr_le ?_)
    intro w hw j hj
    by_cases he : j = i
    · subst j
      exact hw.2
    exact hw.1 _ (mem_erase.mpr ⟨he,hj⟩)

def Quota (S : Finset I) (s : I → ℕ) : Prop :=
  ∀ t : ℕ, #(S.filter fun i => s i ≤ t) ≤ t

lemma quota_pos {S : Finset I} {s : I → ℕ} (h : Quota S s) {i : I} (hi : i ∈ S) :
    0 < s i := by
  have hp : (S.filter fun j => s j ≤ s i).Nonempty :=
    ⟨i,mem_filter.mpr ⟨hi,le_rfl⟩⟩
  exact (card_pos.mpr hp).trans_le (h _)

lemma quota_card {S : Finset I} {s : I → ℕ} (h : Quota S s) (hq : ∀ i ∈ S, s i ≤ q) :
    S.card ≤ q := by
  simpa only [filter_true_of_mem hq] using h q

lemma inv_sqrt_step (n : ℕ) : 1 / √((n : ℝ) + 1) ≤ 2 * √((n : ℝ)+1) - 2 * √n := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
    sq_sqrt (show (0 : ℝ) ≤ n+1 by positivity),
    sq_nonneg (√((n : ℝ)+1) - √n)]

lemma quota_sum {S : Finset I} {s : I → ℕ} (h : Quota S s) :
    ∑ i ∈ S, 1 / √(s i) ≤ 2 * √S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|he
    · simp [he]
    obtain ⟨i,hi,hmax⟩ := S.exists_max_image s he
    have hcard := quota_card h hmax
    have h' : Quota (S.erase i) s :=
      fun t => (card_le_card (filter_subset_filter _ (erase_subset i S))).trans (h t)
    have h₁ := ih _ (erase_ssubset hi) h'
    have h₂ : 1 / √(s i) ≤ 1 / √S.card :=
      one_div_le_one_div_of_le (sqrt_pos.mpr (by exact_mod_cast card_pos.mpr he))
        (sqrt_le_sqrt (by exact_mod_cast hcard))
    rw [← card_erase_add_one hi, Nat.cast_add, Nat.cast_one] at h₂
    rw [← add_sum_erase S _ hi, ← card_erase_add_one hi, Nat.cast_add, Nat.cast_one]
    linarith [inv_sqrt_step (S.erase i).card]

lemma quota_rate [NeZero q] {S : Finset I} {s : I → ℕ}
    (h : Quota S s) (hall : ∀ i ∈ S, s i ≤ q) :
    ∑ i ∈ S, rate q (s i) ≤ 2 * log (levels q) := by
  have hq := NeZero.pos q
  have hcard := quota_card h hall
  have hs : ∑ i ∈ S, 1 / √(s i) ≤ 2 * √q := by
    refine (quota_sum h).trans ?_
    gcongr
  calc
    _ = log (levels q) / √q * ∑ i ∈ S, 1 / √(s i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [rate, clip_of_mem (quota_pos h hi) (hall i hi),
        sqrt_mul (by positivity), div_mul_eq_div_div, div_eq_mul_one_div]
    _ ≤ log (levels q) / √q * (2 * √q) :=
      mul_le_mul_of_nonneg_left hs (div_nonneg (log_levels_nonneg q) (sqrt_nonneg _))
    _ = _ := by field_simp

lemma quota_vote [NeZero q] {S : Finset I} {s : I → ℕ}
    (h : Quota S s) (hall : ∀ i ∈ S, s i ≤ q) (c : I → Fin R) :
    1 / (q : ℝ)^4 ≤ pr (fun w : Fin R → Fin q => ∀ i ∈ S, vote (s i) (w (c i))) := by
  refine le_trans ?_ (pr_nested c s S vote fun _ _ hab x => vote_mono x hab)
  refine le_trans ?_ (prod_le_prod (f := fun i => exp (-(rate q (s i))))
    (fun _ _ => (exp_pos _).le) (fun _ _ => vote_ge _ _))
  rw [← exp_sum, sum_neg_distrib]
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have he : 1 / (q : ℝ)^4 = exp (-(2 * log (levels q))) := by
    rw [log_levels, show 2 * (2 * log q) = ((4 : ℕ) : ℝ) * log q by norm_num; ring,
      exp_neg, exp_nat_mul, exp_log hq, one_div]
  rw [he, exp_le_exp, neg_le_neg_iff]
  exact quota_rate h hall

end ShortRecords.Table
