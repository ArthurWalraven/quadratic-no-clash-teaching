import TeachingOrders.Padding
import NearQuadraticTeaching.Main

open Finset NQT

namespace TeachingOrders

/-- The height choice used in the original near-quadratic estimate. -/
theorem choose_height {d : ℕ} (hd : ⌈2 * Cthree * 173058⌉₊ + 3 ≤ d) :
    ∃ k : ℕ, 173057 ≤ k ∧ cutoff k + pBound k (cutoff k) + 2 ≤ d ∧
      1 / (2 * Cthree) * (d : ℝ) ^ 2 / Real.log d ≤ (k : ℝ) + 1 := by
  have hC : 0 < Cthree := by
    unfold Cthree
    positivity
  have hC1 : 1 ≤ Cthree := by
    unfold Cthree
    norm_num
  have hd3 : 3 ≤ d := by omega
  have hdR : 2 * Cthree * 173058 ≤ (d : ℝ) := by
    have h1 := Nat.le_ceil (2 * Cthree * 173058)
    have h2 : ((⌈2 * Cthree * 173058⌉₊ : ℕ) : ℝ) ≤ d := by
      exact_mod_cast (by omega : ⌈2 * Cthree * 173058⌉₊ ≤ d)
    linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log d := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hd0]
    have := Real.exp_one_lt_d9
    have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    linarith
  have hLd : L ≤ d := by
    have := Real.log_le_sub_one_of_pos hd0
    rw [hL]
    linarith
  have hden : 0 < 2 * Cthree * L := by positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (d : ℝ) ^ 2 / (2 * Cthree * L) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    positivity
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊X⌋₊ := ⟨_, rfl⟩
  have hkX : (k : ℝ) ≤ X := by
    rw [hk]
    exact Nat.floor_le hX0
  have hXk : X < k + 1 := by
    rw [hk]
    exact Nat.lt_floor_add_one X
  have hXbig : (173058 : ℝ) ≤ X := by
    rw [hX, le_div_iff₀ hden]
    calc 173058 * (2 * Cthree * L) = (2 * Cthree * 173058) * L := by ring
      _ ≤ d * L := mul_le_mul_of_nonneg_right hdR (by linarith)
      _ ≤ d * d := mul_le_mul_of_nonneg_left hLd hd0.le
      _ = (d : ℝ) ^ 2 := by ring
  have hk1 : 173057 ≤ k := by
    have h1 : (173057 : ℝ) < (k : ℝ) + 1 := by linarith
    have h2 : 173057 < k + 1 := by exact_mod_cast h1
    omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hXd : X ≤ (d : ℝ) ^ 2 := by
    rw [hX]
    apply div_le_self (by positivity)
    nlinarith
  have hlogk : Real.log k ≤ 2 * L := by
    have h1 : Real.log k ≤ Real.log ((d : ℝ) ^ 2) := Real.log_le_log hkpos (hkX.trans hXd)
    rw [Real.log_pow] at h1
    push_cast at h1
    rw [hL]
    exact h1
  have hlogk0 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  refine ⟨k, hk1, ?_, ?_⟩
  · have h1 := vc_sq_le hk1
    have h2 : Cthree * k * Real.log k ≤ (d : ℝ) ^ 2 := by
      calc Cthree * k * Real.log k ≤ Cthree * X * (2 * L) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hkX hC.le) hlogk hlogk0
            exact mul_nonneg hC.le hX0
        _ = (d : ℝ) ^ 2 := by
            rw [hX]
            field_simp
    have h3 : ((cutoff k + pBound k (cutoff k) + 2 : ℕ) : ℝ) ≤ d :=
      (sq_le_sq₀ (Nat.cast_nonneg _) hd0.le).1 (h1.trans h2)
    exact Nat.cast_le.1 h3
  · have hcX : 1 / (2 * Cthree) * (d : ℝ) ^ 2 / Real.log d = X := by
      rw [hX, ← hL]
      field_simp
    rw [hcX]
    exact hXk.le

end TeachingOrders
