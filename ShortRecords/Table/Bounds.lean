import ShortRecords.Table.Growth

/-!
# Error estimates at the construction scales
-/

open Filter Real
open scoped Classical

noncomputable section

namespace ShortRecords.Table

variable {q n r : ℕ} {z : ℝ}

lemma rectangle_decay {x y t : ℝ} {a b d : ℕ} (ht : 1 ≤ t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ t^a) (hv : y ≤ 1 / t^b)
    (hab : a + 1 ≤ b) (hd : d ≠ 0) : (x*y)^d ≤ 1 / t := by
  have ht' : 0 < t := by linarith
  have he : x*y ≤ 1 / t := by
    refine (mul_le_mul hu hv hy (by positivity)).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) ht', one_mul, ← pow_succ]
    exact pow_le_pow_right₀ ht hab
  exact (pow_le_of_le_one (mul_nonneg hx hy) (he.trans ((div_le_one ht').mpr ht)) hd).trans he

namespace Sizing

lemma pow_decay {x : ℝ} {a b d : ℕ} (h : Sizing q r n z)
    (hx : 0 ≤ x) (hu : x ≤ 1 / z^a) (he : a * b = 8 * d) :
    x^b ≤ 1 / (q : ℝ)^d := by
  refine (pow_le_pow_left₀ hx hu _).trans ?_
  rw [div_pow, one_pow, ← pow_mul, he, pow_mul, h.power]

lemma rate_small (h : Sizing q r n z) : rate q 0 ≤ 1 / z^2 := by
  have hz := h.zpos
  have hs : √(q : ℝ) = z^4 := by
    rw [← h.power, show z^8 = (z^4)^2 by ring, sqrt_sq (by positivity)]
  rw [rate, show clip q 0 = 1 by simp [clip], Nat.cast_one, mul_one, hs, log_levels,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have he : 2 * log q ≤ z^2 := by nlinarith [h.logs,h.small,h.zlarge]
  nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg z)]

lemma rate_one (h : Sizing q r n z) : rate q 0 ≤ 1 := by
  have hz := h.zpos
  exact h.rate_small.trans ((div_le_one (by positivity)).mpr (by nlinarith [h.zlarge]))

lemma ordinary_decay (h : Sizing q r n z) :
    ((q : ℝ)^20 * q^10 * rate q 0^128)^128 ≤ 1 / (q : ℝ) := by
  have hq : 0 < q := by exact_mod_cast h.qpos
  let : NeZero q := ⟨hq.ne'⟩
  have hr := rate_nonneg q 0
  rw [← pow_add]
  exact rectangle_decay h.qlarge (by positivity) (by positivity) le_rfl
    (h.pow_decay (d := 32) hr h.rate_small (by decide)) (by decide) (by decide)

lemma base_small (h : Sizing q r n z) :
    (2^32 : ℝ)^2 * (2^r)^2 / n ≤ 1 / z^4 := by
  have hz := h.zpos
  have hn : (q : ℝ) ≤ n := by linarith [h.low,h.qpos]
  refine (div_le_div₀ (show 0 ≤ z^2 * z^2 by positivity)
    (mul_le_mul (pow_le_pow_left₀ (by positivity) h.constant _)
      (pow_le_pow_left₀ (by positivity) h.width_small _) (by positivity) (sq_nonneg _))
    h.qpos hn).trans ?_
  rw [← h.power]
  apply le_of_eq
  field_simp

lemma cube_decay (h : Sizing q r n z) :
    ((n : ℝ) * (q : ℝ)^10 * (2^r * ((2^32 : ℝ)^2 * (2^r)^2 / n)^32))^(2^32 : ℕ)
      ≤ 1 / (q : ℝ) := by
  have hh : (2 : ℝ)^r ≤ q := h.width_small.trans h.zle
  have he : (n : ℝ) * (q : ℝ)^10 * (2^r : ℝ) ≤ (q : ℝ)^13 := by
    calc
      _ ≤ (q : ℝ)^2 * (q : ℝ)^10 * q := by gcongr; exact h.n_upper
      _ = _ := by ring
  rw [← mul_assoc]
  exact rectangle_decay h.qlarge (by positivity) (by positivity) he
    (h.pow_decay (d := 16) (by positivity) h.base_small (by decide)) (by decide) (by positivity)

lemma exp_decay {A E : ℝ} (h : Sizing q r n z)
    (ha : A ≤ ((q : ℝ)^25)^q) (he : (q : ℝ)^5 ≤ E) :
    A * exp (-E) ≤ 1 / q := by
  have hlog : log q ≤ (q : ℝ) := (log_le_sub_one_of_pos h.qpos).trans (by linarith)
  have he' : (q : ℝ) * (25 * log q) + log q ≤ E := by
    calc
      _ ≤ 26 * (q : ℝ)^2 := by
        nlinarith [h.large, mul_le_mul_of_nonneg_left hlog h.qpos.le]
      _ ≤ (q : ℝ)^3 := by
        rw [pow_succ]
        exact (mul_comm _ _).le.trans
          (mul_le_mul_of_nonneg_left (by linarith [h.large]) (sq_nonneg _))
      _ ≤ (q : ℝ)^5 := pow_le_pow_right₀ h.qlarge (by decide)
      _ ≤ E := he
  refine (mul_le_mul_of_nonneg_right ha (exp_pos _).le).trans ?_
  have hpow : ((q : ℝ)^25)^q = exp ((q : ℝ) * (25 * log q)) := by
    rw [exp_nat_mul,show (25:ℝ) = ↑(25:ℕ) by norm_num,exp_nat_mul,exp_log h.qpos]
  have hinv : 1 / (q : ℝ) = exp (-(log q)) := by rw [exp_neg, exp_log h.qpos,one_div]
  rw [hpow,hinv,← exp_add,exp_le_exp]
  linarith

lemma list_decay (h : Sizing q r n z) :
    ((q : ℝ)^20 * ((q+1) * n) + 1)^q * exp (-((q : ℝ)^10 * (1 / (q : ℝ)^5))) ≤
      1 / (q : ℝ) := by
  apply h.exp_decay
  · have hs : (q:ℝ)+1 ≤ (q:ℝ)^2 := by nlinarith [h.large]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ (q:ℝ)^20 * ((q:ℝ)^2 * (q:ℝ)^2) + 1 := by gcongr; exact h.n_upper
      _ = (q:ℝ)^24 + 1 := by ring
      _ ≤ (q:ℝ)^25 := by
        have h₁ : 1 ≤ (q : ℝ)^24 := one_le_pow₀ h.qlarge
        have h₂ : (2 : ℝ) ≤ q := by linarith [h.large]
        rw [show (25:ℕ) = 24 + 1 by rfl, pow_succ _ 24]
        nlinarith
  · have hq := h.qpos
    apply le_of_eq
    field_simp

lemma density_decay (h : Sizing q r n z) :
    ((q : ℝ)^10 * q) * exp (-((q : ℝ)^20 / q)) ≤ 1 / (q : ℝ) := by
  have hq : 512 ≤ q := by exact_mod_cast h.large
  apply h.exp_decay
  · rw [← pow_succ,← pow_mul]
    exact pow_le_pow_right₀ h.qlarge (by omega)
  rw [le_div_iff₀ h.qpos, ← pow_succ]
  exact pow_le_pow_right₀ h.qlarge (by decide)

lemma errors (h : Sizing q r n z) :
    Errors q (versions q) (colors q) r n 128 32 := by
  have hm : (versions q : ℝ) = (q : ℝ)^10 := by
    rw [versions, levels, ← pow_mul,Nat.cast_pow]
  have hc : (colors q : ℝ) = (q : ℝ)^20 := by
    rw [colors, levels, ← pow_mul,Nat.cast_pow]
  have hq : 512 ≤ q := by exact_mod_cast h.large
  refine ⟨by omega,h.rate_one,h.logs,?_,?_,?_,?_⟩
  · rw [hc,hm]
    exact h.list_decay
  · rw [hc,hm]
    exact h.density_decay
  · rw [hc,hm]
    exact h.ordinary_decay
  · rw [hm]
    exact h.cube_decay

end Sizing

end ShortRecords.Table
