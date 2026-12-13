import Quadratic.MaskProof.Scale

open Real ShortRecords.Table
open scoped Classical

noncomputable section

namespace Quadratic.MaskProof.Scale

variable {n q k m L M R : ℕ} (h : Scale n q k m L M R)

include h

theorem nlarge : 512 ≤ (n : ℝ) := by exact_mod_cast h.large

theorem npos : (0 : ℝ) < n := by linarith [h.nlarge]

theorem qlarge : 512 ≤ q := by
  rw [h.square]
  have := h.large
  exact h.large.trans (le_self_pow₀ (by omega) (by decide))

theorem qpos : (0 : ℝ) < q := by have := h.qlarge; exact_mod_cast (by omega : 0 < q)

theorem powers : (n : ℝ)^4 = k := by
  rw [h.depth,h.square,Nat.cast_pow,Nat.cast_pow,← pow_mul]

theorem klarge : 1000000 ≤ (k : ℝ) := by
  rw [← h.powers]
  exact le_trans (by norm_num : (1000000 : ℝ) ≤ 512^4)
    (pow_le_pow_left₀ (by norm_num) h.nlarge _)

theorem kone : (1 : ℝ) ≤ k := by linarith [h.klarge]

theorem kpos : (0 : ℝ) < k := by linarith [h.klarge]

theorem q_le : (q : ℝ) ≤ k := by
  rw [h.depth, Nat.cast_pow]
  exact le_self_pow₀ (by exact_mod_cast (show 1 ≤ q by have := h.qlarge; omega)) (by decide)

theorem width_le : (M : ℝ) ≤ k := by
  rw [← h.powers]
  exact le_trans (by exact_mod_cast h.range.2.2 : (M : ℝ) ≤ n)
    (le_self_pow₀ (by linarith [h.nlarge]) (by decide))

theorem Rpos : (0 : ℝ) < R := by
  have ht : (k : ℝ)^60 ≤ R := by exact_mod_cast h.low
  exact lt_of_lt_of_le (pow_pos h.kpos _) ht

theorem rate_eq : rate q q = log k / q := by
  have hq : 0 < q := by have := h.qlarge; omega
  rw [rate, clip_of_mem hq le_rfl, ← sq, sqrt_sq (by positivity), h.depth]
  rfl

theorem rate_lo : 64 / (q : ℝ) ≤ rate q q := by
  rw [h.rate_eq]
  exact div_le_div_of_nonneg_right h.logs (by positivity)

theorem window : M * rate q q ≤ 1 / (n : ℝ) := by
  have hn := h.npos
  rw [h.rate_eq, ← mul_div_assoc, h.square, Nat.cast_pow, div_le_div_iff₀
    (by positivity) hn, one_mul, sq]
  exact mul_le_mul_of_nonneg_right h.small hn.le

theorem rate_hi : rate q q ≤ 1 / (n : ℝ) := by
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast h.range.1.trans h.range.2.1
  exact (le_mul_of_one_le_left ((by positivity : 0 ≤ 64 / (q : ℝ)).trans h.rate_lo) hm).trans h.window

theorem inv_small : 1 / (n : ℝ) ≤ 1 / 64 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [h.nlarge])

theorem copies_eq : (m : ℝ) = (k : ℝ)^10 := by rw [h.copies,Nat.cast_pow]

theorem pow_add_one {x : ℝ} {a : ℕ} (hx : x ≤ (k : ℝ)^a) :
    x + 1 ≤ (k : ℝ)^(a+1) := by
  rw [pow_succ]
  have hi : (2 : ℝ) ≤ k := by linarith [h.klarge]
  nlinarith [one_le_pow₀ (n := a) h.kone]

end Quadratic.MaskProof.Scale

end
