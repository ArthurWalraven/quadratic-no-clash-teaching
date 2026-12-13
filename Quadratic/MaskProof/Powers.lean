import Quadratic.MaskProof.Tails

/-!
# Power savings from rare hits and rare collisions
-/

open Real ShortRecords.Table
open scoped Classical

noncomputable section

namespace Quadratic.MaskProof.Scale

variable {n q k m L M R : ℕ} (h : Scale n q k m L M R)

include h

theorem slot_size :
    (Fintype.card (Slot q k m) : ℝ) ≤ (k : ℝ)^12 := by
  simp only [Slot, Letter, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, h.copies_eq]
  exact (mul_le_mul_of_nonneg_right h.q_le (by positivity)).trans_eq (by ring)

theorem entry_size :
    (Fintype.card (Pair q m) : ℝ) + 1 ≤ (k : ℝ)^12 := by
  apply h.pow_add_one
  simp only [Pair,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,h.copies_eq]
  exact (mul_le_mul_of_nonneg_right h.q_le (by positivity)).trans_eq (by ring)

theorem map_size {K : Type} [Fintype K] (hr : Fintype.card K = R) :
    (Fintype.card (MapEntry q K) : ℝ) + 1 ≤ (k : ℝ)^124 := by
  apply h.pow_add_one
  simp only [MapEntry,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,hr]
  have hu : (R : ℝ) ≤ (k : ℝ)^61 := by exact_mod_cast h.high
  exact (mul_le_mul h.q_le (mul_self_le_mul_self (by positivity) hu) (by positivity)
    h.kpos.le).trans_eq (by ring)

theorem collision_decay :
    (Fintype.card (Slot q k m) : ℝ)^2 * (1 / (R : ℝ)) ≤ 1 / (k : ℝ) := by
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    h.slot_size _) (by positivity)) ?_
  rw [← pow_mul, mul_one_div, div_le_div_iff₀ h.Rpos h.kpos, one_mul, ← pow_succ]
  exact (pow_le_pow_right₀ h.kone (by decide : 12*2+1 ≤ 60)).trans (by exact_mod_cast h.low)

theorem all_maps_decay : (1 / (n : ℝ))^1000 = 1 / (k : ℝ)^250 := by
  rw [div_pow,one_pow,← h.powers, ← pow_mul]

theorem wide_decay :
    q * ((R : ℝ) * m * rate q q ^ 1000)^1000 ≤ 1 / (k : ℝ) := by
  have ht := (by positivity : 0 ≤ 64 / (q : ℝ)).trans h.rate_lo
  have h₁ := (pow_le_pow_left₀ ht h.rate_hi 1000).trans_eq h.all_maps_decay
  have hu : (R : ℝ) * m ≤ (k : ℝ)^71 := by
    rw [h.copies_eq]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h.high : (R : ℝ) ≤ (k : ℝ)^61)
      (by positivity)).trans_eq (by ring)
  have he := rectangle_decay (t := (k : ℝ)^2) (a := 36) (b := 125) (d := 1000)
    (one_le_pow₀ h.kone) (by positivity) (pow_nonneg ht 1000)
    (hu.trans (by rw [← pow_mul]; exact pow_le_pow_right₀ h.kone (by decide)))
    (by rw [← pow_mul]; exact h₁) (by decide) (by decide)
  refine (mul_le_mul h.q_le he
    (pow_nonneg (mul_nonneg (by positivity) (pow_nonneg ht 1000)) 1000) h.kpos.le).trans ?_
  rw [mul_one_div, div_le_div_iff₀ (pow_pos h.kpos _) h.kpos,one_mul,sq]

theorem step_decay :
    (1000 : ℝ)^2 * (↑(1000000 * M : ℕ) + 1) / R + (1 / (n : ℝ))^1000 ≤
      1 / (k : ℝ)^30 := by
  have hs : (↑(1000000 * M : ℕ) : ℝ) + 1 ≤ (k : ℝ)^3 := by
    apply h.pow_add_one
    rw [Nat.cast_mul, sq]
    exact mul_le_mul (by exact_mod_cast h.klarge) h.width_le (by positivity) h.kpos.le
  have hu : (1000 : ℝ)^2 * (↑(1000000 * M : ℕ) + 1) / R ≤ 1 / (k : ℝ)^31 := by
    rw [div_le_div_iff₀ h.Rpos (pow_pos h.kpos _), one_mul]
    have hm := mul_le_mul (by linarith [h.klarge] : (1000:ℝ)^2 ≤ k) hs
      (by positivity) h.kpos.le
    refine (mul_le_mul_of_nonneg_right hm (pow_nonneg h.kpos.le _)).trans ?_
    rw [← pow_succ',← pow_add]
    exact (pow_le_pow_right₀ h.kone (by decide : 3+1+31 ≤ 60)).trans (by exact_mod_cast h.low)
  have hv : (1 / (n : ℝ))^1000 ≤ 1 / (k : ℝ)^31 := by
    rw [h.all_maps_decay]
    exact one_div_le_one_div_of_le (pow_pos h.kpos _) (pow_le_pow_right₀ h.kone (by decide))
  refine (add_le_add hu hv).trans ?_
  rw [← add_div, div_le_div_iff₀ (pow_pos h.kpos _) (pow_pos h.kpos _), one_mul,
    pow_succ' _ 30]
  exact mul_le_mul_of_nonneg_right (by linarith [h.klarge]) (by positivity)

end Quadratic.MaskProof.Scale

end
