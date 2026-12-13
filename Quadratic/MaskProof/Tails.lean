import Quadratic.MaskProof.Parameters

/-!
# Union bounds for the common versions and density
-/

open Real ShortRecords.Table
open scoped Classical

noncomputable section

namespace Quadratic.MaskProof.Scale

variable {n q k m L M R : ℕ} (h : Scale n q k m L M R)

include h

theorem exp_tail {A E : ℝ} (ha : A ≤ ((k : ℝ)^200)^k) (he : (k : ℝ)^5 ≤ E) :
    A * exp (-E) ≤ 1 / k := by
  have hlog : log k ≤ (k : ℝ) := (log_le_sub_one_of_pos h.kpos).trans (by linarith)
  have he' : (k : ℝ) * (200 * log k) + log k ≤ E := by
    calc
      _ ≤ 201 * (k : ℝ)^2 := by
        nlinarith [h.klarge, mul_le_mul_of_nonneg_left hlog h.kpos.le]
      _ ≤ (k : ℝ)^3 := by
        rw [pow_succ]
        exact (mul_comm _ _).le.trans
          (mul_le_mul_of_nonneg_left (by linarith [h.klarge]) (sq_nonneg _))
      _ ≤ (k : ℝ)^5 := pow_le_pow_right₀ h.kone (by decide)
      _ ≤ E := he
  refine (mul_le_mul_of_nonneg_right ha (exp_pos _).le).trans ?_
  have hpow : ((k : ℝ)^200)^k = exp ((k : ℝ) * (200 * log k)) := by
    rw [exp_nat_mul,show (200:ℝ) = ↑(200:ℕ) by norm_num,exp_nat_mul,exp_log h.kpos]
  have hinv : 1 / (k : ℝ) = exp (-(log k)) := by rw [exp_neg, exp_log h.kpos,one_div]
  rw [hpow,hinv,← exp_add,exp_le_exp]
  linarith

theorem miss_decay :
    q * (((R : ℝ) + 1)^(3*q) * exp (-(m * (1 / (k : ℝ)^3)))) ≤ 1 / k := by
  rw [← mul_assoc]
  apply h.exp_tail
  · have hs : (R : ℝ) + 1 ≤ (k : ℝ)^62 := h.pow_add_one (by exact_mod_cast h.high)
    refine (mul_le_mul h.q_le (pow_le_pow_left₀ (by positivity) hs _) (by positivity)
      h.kpos.le).trans ?_
    rw [← pow_mul, ← pow_succ', ← pow_mul]
    have hq : q ≤ k := by exact_mod_cast h.q_le
    exact pow_le_pow_right₀ h.kone (by have := h.qlarge; omega)
  rw [h.copies_eq, mul_one_div,le_div_iff₀ (pow_pos h.kpos _), ← pow_add]
  exact pow_le_pow_right₀ h.kone (by decide)

theorem density_decay :
    (2 : ℝ)^q * ((m : ℝ)^q * exp (-(R * rate q q / 16))) ≤ 1 / (k : ℝ) := by
  rw [← mul_assoc, ← mul_pow]
  apply h.exp_tail
  · rw [h.copies_eq]
    refine le_trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith [h.klarge] : (2 : ℝ) ≤ k)
        (pow_nonneg h.kpos.le 10)) _) ?_
    rw [← pow_succ', ← pow_mul, ← pow_mul]
    have hq : q ≤ k := by exact_mod_cast h.q_le
    exact pow_le_pow_right₀ h.kone (by omega)
  have hlo : (k : ℝ)^60 ≤ R := by exact_mod_cast h.low
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul hlo h.rate_lo (by positivity) h.Rpos.le) (by norm_num))
  rw [le_div_iff₀ (by norm_num), ← mul_div_assoc,le_div_iff₀ h.qpos]
  calc
    _ ≤ (k : ℝ)^5 * 16 * k := by gcongr; exact_mod_cast h.q_le
    _ = (k : ℝ)^6 * 16 := by ring
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ h.kone (by decide)) (by norm_num)
      (by norm_num) (by positivity)

end Quadratic.MaskProof.Scale

end
