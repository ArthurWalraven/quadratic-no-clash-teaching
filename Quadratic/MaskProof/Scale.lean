import Quadratic.MaskProof.Anchors
import ShortRecords.Table.Bounds

/-!
# Choosing the field and the mask scales
-/

open Filter Real ShortRecords.Table
open scoped Classical

noncomputable section

namespace Quadratic.MaskProof

structure Scale (n q k m L M R : ℕ) : Prop where
  large : 512 ≤ n
  square : q = n^2
  depth : k = q^2
  copies : m = k^10
  range : 1 ≤ L ∧ L ≤ M ∧ M ≤ n
  logs : 64 ≤ log k
  small : (M : ℝ) * log k ≤ n
  low : k^60 ≤ R
  high : R ≤ k^61

theorem field_size {k : ℕ} (hk : 1 < k) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K), k^60 ≤ Fintype.card K ∧
      Fintype.card K ≤ k^61 := by
  have ht : 1 < k^60 := one_lt_pow₀ hk (by decide)
  let d := Nat.clog 2 (k^60)
  have hd : 0 < d := Nat.clog_pos (by decide) ht
  let K := GaloisField 2 d
  let : Fintype K := Fintype.ofFinite K
  have hn : Fintype.card K = 2^d := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ hd.ne']
  refine ⟨K,inferInstance,inferInstance,?_⟩
  rw [hn]
  obtain ⟨hl,hu⟩ := dyadic_bounds _ ht
  exact ⟨hl,hu.le.trans ((Nat.mul_le_mul_right _ hk).trans_eq (pow_succ' _ 60).symm)⟩

theorem bits_estimate {k : ℕ} (hk : 1 < k) (hl : 1 ≤ log k) :
    (Nat.clog 2 k : ℝ) ≤ 4 * log k := by
  have hk' : 0 < k := by omega
  have h₁ : (2:ℝ)^(Nat.clog 2 k) < 2*k := by exact_mod_cast (dyadic_bounds _ hk).2
  have h₂ := log_lt_log (by positivity) h₁
  rw [log_pow, log_mul (by norm_num) (by positivity)] at h₂
  have low : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have hi : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  linarith [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 k))]

theorem scales : ∀ᶠ n : ℕ in atTop,
    ∃ (K : Type) (_ : Field K) (_ : Fintype K),
      Scale n (n^2) (depth n) (copies n) (batch n) (width n) (Fintype.card K) := by
  filter_upwards [sizing_eventually] with n hn
  obtain ⟨z,h⟩ := hn
  have hlarge : 512 ≤ n := by exact_mod_cast h.large
  have hk : 1 < depth n :=
    one_lt_pow₀ (one_lt_pow₀ (by omega : 1 < n) (by decide)) (by decide)
  obtain ⟨K,hK,iK,hlo,hhi⟩ := field_size hk
  have he : log (depth n) = 4 * log n := by
    rw [depth, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow]
    norm_num
    ring
  have hl : 64 ≤ log (depth n) := by linarith [h.logs]
  have hb : (bits n : ℝ) ≤ z := by
    have := bits_estimate hk (by linarith)
    change (bits n : ℝ) ≤ 4 * log (depth n) at this
    linarith [h.small,h.logs]
  have hp : 1 ≤ bits n := Nat.clog_pos (by decide) hk
  have hm : (width n : ℝ) ≤ z^3 := by
    rw [width,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hb _
  have hz : 1 ≤ z := by linarith [h.zlarge]
  have hs : (width n : ℝ) ≤ n :=
    hm.trans ((pow_le_pow_right₀ hz (by decide : (3:ℕ) ≤ 8)).trans_eq h.power)
  refine ⟨K,hK,iK,hlarge,rfl,rfl,rfl,⟨one_le_pow₀ hp,pow_le_pow_right₀ hp
    (by decide),by exact_mod_cast hs⟩,hl,?_,hlo,hhi⟩
  refine (mul_le_mul hm (by linarith [h.small,h.logs] : log (depth n) ≤ z)
    (by linarith) (by positivity)).trans ?_
  rw [← pow_succ]
  exact (pow_le_pow_right₀ hz (by decide : (4:ℕ) ≤ 8)).trans_eq h.power

end Quadratic.MaskProof

end
