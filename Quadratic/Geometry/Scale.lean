import Quadratic.Geometry.Field

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic

def budget (A : ℕ) := 2000 * (A + 1)

theorem affordable (A n : ℕ) (hn : 1 ≤ n) : cost (A * n^2) + 1 ≤ n^2 * budget A := by
  have hn' := Nat.pow_le_pow_left hn 2
  unfold cost budget
  rw [mul_left_comm,mul_add (n^2) A 1,mul_one, mul_comm (n^2) A]
  omega

theorem select_depth (A n₀ d : ℕ) (hn : 1 ≤ n₀) (hd : n₀ ^ 2 * budget A ≤ d) :
    ∃ n ≥ n₀, cost (A * n^2) + 1 ≤ d ∧
      1 / ((4 : ℝ) * budget A)^2 * (d : ℝ)^2 ≤ (↑(depth n + 1 : ℕ) : ℝ) ∧
      (↑(depth n + 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ)^2 := by
  let B := budget A
  have hb : 0 < B := by unfold B budget;omega
  let n := Nat.sqrt (d/B)
  have hn₀ : n₀ ≤ n := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hb).mpr hd)
  have hn' := hn.trans hn₀
  have hlow : n^2 * B ≤ d := (Nat.le_div_iff_mul_le hb).mp (Nat.sqrt_le' _)
  have hhigh : d ≤ (4 * B) * n^2 := by
    calc
      _ ≤ (n + 1)^2 * B := ((Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_sqrt' _)).le
      _ ≤ (2*n)^2 * B := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = (4 * B) * n^2 := by ring
  refine ⟨n,hn₀,(affordable A n hn').trans hlow,?_,?_⟩
  · have hb' : (0 : ℝ) < budget A := by exact_mod_cast hb
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    have h : d^2 ≤ (4 * B)^2 * (depth n + 1) := by
      calc
        _ ≤ ((4 * B) * n^2)^2 := Nat.pow_le_pow_left hhigh _
        _ = (4 * B)^2 * depth n := mul_pow _ _ _
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_succ _)
    exact_mod_cast h
  have ht := (Nat.le_mul_of_pos_right (n^2) hb).trans hlow
  have hpos : 0 < depth n := by unfold depth;positivity
  have h : depth n + 1 ≤ 2 * d^2 := by
    have := Nat.pow_le_pow_left ht 2
    unfold depth at *
    omega
  exact_mod_cast h

end Quadratic

end
