import ShortRecords.Table.Uniform

/-!
# Discrete ordinary tests at the prescribed exponential threshold
-/

open Finset Real
open scoped Classical

noncomputable section

namespace ShortRecords.Table

variable {q s R C : ℕ}

def clip (q s : ℕ) := max 1 (min s q)

def rate (q s : ℕ) : ℝ := log (levels q) / √((q : ℝ) * clip q s)

def fraction (q s : ℕ) : ℝ := 1 - exp (-(rate q s))

def draw (v : Fin q) : ℝ := ((v.val : ℝ) + 1) / q

def vote (s : ℕ) (v : Fin q) : Prop := fraction q s < draw v

lemma draw_range (v : Fin q) : draw v ∈ Set.Icc (0 : ℝ) 1 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.zero_lt_of_lt v.isLt
  constructor
  · unfold draw
    positivity
  unfold draw
  rw [div_le_one hq]
  exact_mod_cast v.isLt

lemma exp_neg_linear {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    exp (-x) ≤ 1 - x / 2 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos x)]
  have he := add_one_le_exp x
  nlinarith [mul_nonneg (sub_nonneg.mpr (show x / 2 ≤ 1 by linarith)) (sub_nonneg.mpr he),
    mul_nonneg hx (sub_nonneg.mpr h1)]

lemma exp_neg_twice {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    exp (-(2*x)) ≤ 1 - x := by
  simpa using exp_neg_linear (by positivity : 0 ≤ 2*x) (by linarith)

lemma clip_of_mem (hs : 0 < s) (hsq : s ≤ q) : clip q s = s :=
  (congrArg (max 1) (min_eq_left hsq)).trans (max_eq_right hs)

lemma log_levels (q : ℕ) : log (levels q) = 2 * log q := by
  simp [levels, log_pow]

variable [NeZero q]

lemma log_levels_nonneg (q : ℕ) [NeZero q] : 0 ≤ log (levels q) := by
  rw [log_levels]
  exact mul_nonneg (by norm_num) (log_nonneg (by exact_mod_cast NeZero.pos q))

lemma rate_nonneg (q s : ℕ) [NeZero q] : 0 ≤ rate q s :=
  div_nonneg (log_levels_nonneg _) (sqrt_nonneg _)

lemma rate_le {s t : ℕ} (h : s ≤ t) : rate q t ≤ rate q s := by
  have hq := NeZero.pos q
  have hc : 0 < clip q s := le_max_left 1 _
  unfold rate
  refine div_le_div_of_nonneg_left (log_levels_nonneg _) (by positivity) ?_
  unfold clip
  gcongr

lemma fraction_nonneg (q s : ℕ) [NeZero q] : 0 ≤ fraction q s := by
  rw [fraction, sub_nonneg]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (rate_nonneg _ _))

lemma fraction_le (q s : ℕ) : fraction q s ≤ rate q s := by
  unfold fraction
  linarith [add_one_le_exp (-(rate q s))]

lemma fraction_ge (h : rate q s ≤ 1) : rate q s / 2 ≤ fraction q s := by
  unfold fraction
  linarith [exp_neg_linear (rate_nonneg q s) h]

lemma fraction_low (h : rate q s ≤ 1) (hl : 16 ≤ log q) :
    16 / (q : ℝ) ≤ fraction q s := by
  refine le_trans ?_ (fraction_ge h)
  have he : rate q q = 2 * log q / q := by
    rw [rate, log_levels, clip_of_mem (NeZero.pos q) le_rfl, ← sq, sqrt_sq (by positivity)]
  have hq := NeZero.pos q
  have h' : rate q q ≤ rate q s := by
    have hc : 0 < clip q s := le_max_left 1 _
    unfold rate
    refine div_le_div_of_nonneg_left (log_levels_nonneg _) (by positivity) ?_
    have hcc : clip q s ≤ clip q q := by
      unfold clip
      simp only [min_self]
      exact max_le_max le_rfl (min_le_right _ _)
    gcongr
  rw [he] at h'
  have := div_le_div_of_nonneg_right hl (by positivity : 0 ≤ (q : ℝ))
  linarith [mul_div_assoc (2 : ℝ) (log q) q]

lemma vote_mono {s t : ℕ} (v : Fin q) (h : s ≤ t) (hs : vote s v) : vote t v := by
  apply lt_of_le_of_lt _ hs
  unfold fraction
  exact sub_le_sub_left (exp_le_exp.mpr (neg_le_neg (rate_le h))) _

lemma missing_pr (q s : ℕ) [NeZero q] :
    pr (fun v : Fin q => ¬vote s v) = (⌊(q : ℝ) * fraction q s⌋₊ : ℝ) / q := by
  rw [pr_card, Fintype.card_fin]
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hn := fraction_nonneg q s
  have h : (q : ℝ) * fraction q s < q := by
    have h₁ : fraction q s < 1 := sub_lt_self _ (exp_pos _)
    exact (mul_lt_mul_of_pos_left h₁ hq).trans_eq (mul_one _)
  let d : Fin q := ⟨_,(Nat.floor_lt (by positivity)).mpr h⟩
  have eq : (univ.filter fun v : Fin q => ¬vote s v) = Iio d := by
    ext v
    simp only [mem_filter, mem_Iio, Fin.lt_def, mem_univ, true_and]
    rw [vote, not_lt, draw,
      div_le_iff₀ hq, mul_comm, Nat.lt_iff_add_one_le]
    change _ ↔ v.val + 1 ≤ ⌊(q : ℝ) * fraction q s⌋₊
    rw [Nat.le_floor_iff (by positivity)]
    simp
  rw [eq, Fin.card_Iio]

lemma missing_le (q s : ℕ) [NeZero q] :
    pr (fun v : Fin q => ¬vote s v) ≤ fraction q s := by
  rw [missing_pr, div_le_iff₀ (by exact_mod_cast NeZero.pos q), mul_comm (fraction q s)]
  exact Nat.floor_le (mul_nonneg (by positivity) (fraction_nonneg q s))

lemma missing_ge (hp : 16 / (q : ℝ) ≤ fraction q s) :
    15 * fraction q s / 16 ≤ pr (fun v : Fin q => ¬vote s v) := by
  have hq := NeZero.pos q
  rw [missing_pr, le_div_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at hp
  linarith [Nat.lt_floor_add_one (q * fraction q s)]

lemma vote_ge (q s : ℕ) [NeZero q] :
    exp (-(rate q s)) ≤ pr (vote (q := q) s) := by
  have h := missing_le q s
  rw [pr_not, fraction] at h
  linarith

section LowerTail

variable {X : Type} [Fintype X] [Nonempty X]

lemma exp_count (P : X → Prop) [DecidablePred P] (n : ℕ) :
    avg (fun w : Fin n → X =>
      exp (-(↑(#(univ.filter fun i => P (w i))) : ℝ))) =
      (1 - (1 - exp (-1)) * pr P) ^ n := by
  let f (x : X) := exp (-(if P x then 1 else 0))
  have havg : avg f = 1 - (1 - exp (-1)) * pr P := by
    refine (avg_congr (f := f) (g := fun x => 1 - (1 - exp (-1)) *
        (if P x then 1 else 0)) ?_).trans ?_
    · intro x
      by_cases h : P x <;> simp [h,f]
    · rw [avg_sub, avg_const, avg_mul, pr_card, avg, sum_boole]
  calc
    _ = avg (fun w : Fin n → X => ∏ i, f (w i)) := by
      exact avg_congr fun w => by rw [← sum_boole, ← sum_neg_distrib, exp_sum]
    _ = _ := by rw [avg_prod (fun (_ : Fin n) => f), prod_const, card_univ,
                  Fintype.card_fin, havg]

lemma pr_too_few (P : X → Prop) [DecidablePred P] (n : ℕ) (p : ℝ)
    (hp : 15 * p / 16 ≤ pr P) :
    pr (fun w : Fin n → X =>
      (↑(#(univ.filter fun i => P (w i))) : ℝ) < n * p / 2) ≤ exp (-(n * p / 16)) := by
  have he : exp (-1) ≤ 2 / 5 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [exp_one_gt_d9]
  have h₁ : 0 ≤ 1 - (1 - exp (-1)) * pr P := by
    nlinarith [pr_le_one P, mul_nonneg (exp_pos (-1)).le (pr_nonneg P)]
  have h₂ : 1 - (1 - exp (-1)) * pr P ≤ exp (-(9 * p / 16)) := by
    linarith [mul_nonneg (sub_nonneg.mpr he) (pr_nonneg P), add_one_le_exp (-(9 * p / 16))]
  refine le_trans (b := avg (fun w : Fin n → X =>
    exp (n * p / 2) * exp (-(↑(#(univ.filter fun i => P (w i))) : ℝ)))) ?_ ?_
  · apply avg_le
    intro w
    rw [← exp_add]
    split
    · exact one_le_exp_iff.mpr (by linarith)
    exact (exp_pos _).le
  rw [avg_mul, exp_count]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ n) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul, ← exp_add]
  exact le_of_eq (congrArg exp (by ring))

end LowerTail

def Dense (q s : ℕ) (u : Fin R → Fin q) : Prop :=
  R * fraction q s / 2 ≤ (↑(#(univ.filter fun c => ¬vote s (u c))) : ℝ)

lemma pr_thin (R q s : ℕ) [NeZero q] (h : rate q s ≤ 1) (hl : 16 ≤ log q) :
    pr (fun u : Fin R → Fin q => ¬ Dense q s u) ≤ exp (-(R / (q : ℝ))) := by
  have hp := fraction_low h hl
  simp only [Dense, not_le]
  refine (pr_too_few (fun v => ¬vote s v) R _ (missing_ge hp)).trans ?_
  rw [exp_le_exp, neg_le_neg_iff]
  rw [le_div_iff₀ (by norm_num), div_mul_eq_mul_div, mul_comm (R : ℝ) 16,
    mul_comm (R : ℝ) (fraction q s), mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hp (by positivity)

lemma dense_bound {u : Fin R → Fin q} (h : Dense q s u)
    (hC : 4 ≤ C) (hs : 0 < s) (hsq : s ≤ q) (hr : rate q s ≤ 1) :
    (↑(#(univ.filter fun c => vote s (u c))) : ℝ) ≤
      R * exp (-(log (levels q) / (C * √(q * (s : ℝ))))) := by
  have hcard : (↑(#(univ.filter fun c => vote s (u c))) : ℝ) +
      (↑(#(univ.filter fun c => ¬vote s (u c))) : ℝ) = R := by
    exact_mod_cast (card_filter_add_card_filter_not (s := univ)
      (fun c => vote s (u c))).trans (card_univ.trans (Fintype.card_fin _))
  have hq := NeZero.pos q
  have ht : log (levels q) / (C * √(q * (s : ℝ))) ≤ rate q s / 4 := by
    rw [rate, clip_of_mem hs hsq, div_div]
    refine div_le_div_of_nonneg_left (log_levels_nonneg q) (by positivity) ?_
    rw [mul_comm _ (4 : ℝ)]
    gcongr
    exact_mod_cast hC
  refine le_trans (b := R * (1 - rate q s / 4)) ?_
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · unfold Dense at h
    linarith [mul_le_mul_of_nonneg_left (fraction_ge hr) (Nat.cast_nonneg (α := ℝ) R)]
  linarith [add_one_le_exp (-(log (levels q) / (C * √(q * (s : ℝ)))))]

end ShortRecords.Table
