import ShortRecords.Table.Assemble

/-!
# Dyadic scales and the cost of avoiding the forbidden values
-/

open Filter Real
open scoped Classical

noncomputable section

namespace ShortRecords.Table

variable {q n r : ℕ} {z : ℝ}

structure Sizing (q r n : ℕ) (z : ℝ) : Prop where
  large : 512 ≤ (q : ℝ)
  logs : 16 ≤ log q
  power : z^8 = q
  small : 32 * log q ≤ z
  constant : (2 : ℝ)^32 ≤ z
  low : 128 * (q : ℝ) ≤ n
  high : (n : ℝ) ≤ 256 * q
  width : (2 : ℝ)^r ≤ 32 * log q

lemma dyadic_bounds (x : ℕ) (hx : 1 < x) :
    x ≤ 2 ^ Nat.clog 2 x ∧ 2 ^ Nat.clog 2 x < 2*x := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  have hc := Nat.clog_pos (by decide : 1 < 2) hx
  have h := Nat.mul_lt_mul_of_pos_left (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hx)
    (by decide : 0 < 2)
  rw [← pow_succ', show (Nat.clog 2 x).pred + 1 = _ from Nat.succ_pred_eq_of_pos hc] at h
  exact h

lemma dim_bound (q : ℕ) (hq : 1 < q) (hl : 1 ≤ log q) :
    (2 : ℝ)^dim q ≤ 32 * log q := by
  have hc : 0 < scale q := Nat.clog_pos (by decide) hq
  have hq' : 0 < q := by omega
  have h₁ : (2:ℝ)^scale q < 2*q := by exact_mod_cast (dyadic_bounds _ hq).2
  have h₂ := log_lt_log (by positivity) h₁
  rw [log_pow, log_mul (by norm_num) (by positivity)] at h₂
  have low : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have hi : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have h₃ : (scale q : ℝ) ≤ 4 * log q := by
    linarith [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) (scale q))]
  have h₄ : 1 < unitLog q := by unfold unitLog; omega
  have h₅ : (2:ℝ)^dim q < 2*(2*(scale q : ℝ)) := by
    exact_mod_cast (dyadic_bounds (unitLog q) h₄).2
  linarith

lemma sizing_eventually :
    ∀ᶠ q : ℕ in atTop, ∃ z, Sizing q (dim q) (128 * 2^scale q) z := by
  have ht : Tendsto (fun q : ℕ => (q : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := tendsto_log_atTop.comp ht
  have hr := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp ht
  have hs := ht.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).bound
    (by norm_num : (0:ℝ) < 1/32))
  filter_upwards [eventually_ge_atTop 512, hl.eventually (eventually_ge_atTop 16),
    hr.eventually (eventually_ge_atTop ((2 : ℝ)^32)), hs] with q hq hlog hz hsmall
  change 16 ≤ log q at hlog
  let z := (q : ℝ)^((1:ℝ)/8)
  have hp : z^8 = q := by
    unfold z
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
  have hr' : 32 * log q ≤ z := by
    change ‖log q‖ ≤ (1 : ℝ) / 32 * ‖z‖ at hsmall
    have hz' : 0 ≤ z := by unfold z; positivity
    rw [norm_of_nonneg (log_natCast_nonneg q), norm_of_nonneg hz'] at hsmall
    linarith
  have h1 : 1 < q := by omega
  obtain ⟨h₁,h₂⟩ := dyadic_bounds q h1
  refine ⟨z,by exact_mod_cast hq,hlog,hp,hr',hz,?_,?_,dim_bound q h1 (by linarith)⟩
  · exact_mod_cast Nat.mul_le_mul_left 128 h₁
  · have he : 128 * 2^(scale q) ≤ 256*q := by unfold scale; omega
    exact_mod_cast he

namespace Sizing

lemma qlarge (h : Sizing q r n z) : 1 ≤ (q : ℝ) := by linarith [h.large]

lemma qpos (h : Sizing q r n z) : 0 < (q : ℝ) := by linarith [h.large]

lemma zlarge (h : Sizing q r n z) : 2 ≤ z := by linarith [h.small,h.logs]

lemma zpos (h : Sizing q r n z) : 0 < z := by linarith [h.zlarge]

lemma npos (h : Sizing q r n z) : 0 < (n : ℝ) := by linarith [h.low,h.qpos]

lemma zle (h : Sizing q r n z) : z ≤ q :=
  (le_self_pow₀ (by linarith [h.zlarge] : 1 ≤ z) (by decide : (8:ℕ) ≠ 0)).trans h.power.le

lemma width_small (h : Sizing q r n z) : (2 : ℝ)^r ≤ z := h.width.trans h.small

lemma n_upper (h : Sizing q r n z) : (n : ℝ) ≤ (q : ℝ)^2 := by
  nlinarith [h.high,h.large]

lemma avoid_decay (h : Sizing q r n z) :
    exp (-(log q / 2)) = 1 / z^4 := by
  rw [← h.power, log_pow, exp_neg,
    show (↑(8 : ℕ) * log z / 2 : ℝ) = ↑(4 : ℕ)*log z by norm_num; ring,
    exp_nat_mul, exp_log h.zpos, one_div]

lemma avoid_base (h : Sizing q r n z) {y : ℝ} (hy : y ≤ q) :
    exp (-(2 * (1 / 128))) ≤ 1 - y / n := by
  refine (exp_neg_twice (by norm_num) (by norm_num)).trans (sub_le_sub_left ?_ 1)
  rw [div_le_div_iff₀ h.npos (by norm_num)]
  linarith [h.low]

lemma avoidance (h : Sizing q r n z) {y : ℝ} (hy : y ≤ q) :
    1 / (q : ℝ) ≤ (1 - y / n) ^ (2^r) - (2^r : ℝ)^2 / n := by
  have he : exp (-(log q / 2)) ≤ (1 - y / n) ^ (2^r) := by
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le (h.avoid_base hy) _)
    rw [← exp_nat_mul, exp_le_exp, Nat.cast_pow, Nat.cast_ofNat]
    linarith [h.width]
  have hd : (2^r : ℝ)^2 / n ≤ z^2 / q := by
    refine div_le_div₀ (sq_nonneg _) ?_ h.qpos (by linarith [h.low,h.qpos])
    exact pow_le_pow_left₀ (by positivity) h.width_small _
  rw [h.avoid_decay] at he
  refine le_trans ?_ (sub_le_sub he hd)
  rw [← h.power]
  have hz := h.zpos
  have h₂ : 4 ≤ z^2 := by nlinarith [h.zlarge]
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (sq_nonneg z)]

lemma wide {K : Type} [Field K] [Fintype K] (h : Sizing q r (Fintype.card K) z) :
    WideAvoid q r K := by
  intro Y hy
  exact (h.avoidance (by exact_mod_cast hy)).trans (pr_wide_avoid Y r)

end Sizing

end ShortRecords.Table
