import Quadratic.MaskProof.Density

/-!
# Amplification over anchors
-/

open Finset Real ShortRecords.Table
open scoped Classical

noncomputable section

namespace Quadratic.MaskProof

variable {q k m M : ℕ} {K : Type} [Fintype K] [NeZero q] [NeZero k]

theorem amplify {x R s : ℕ} (he : rate q q = log k / q)
    (hx : (x : ℝ) ≤ R * (1 - s * rate q q / 2)) :
    x^(anchors q) * k^(256*s) ≤ R^(anchors q) := by
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (rate_nonneg q q)
  have hu : (x : ℝ) ≤ R * exp (-(s * rate q q / 128)) := by
    refine hx.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [add_one_le_exp (-(s * rate q q / 128))]
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hh : exp (-(s * rate q q / 128)) ^ (anchors q) * (k : ℝ)^(256*s) = 1 := by
    rw [← exp_nat_mul, he, show (↑(anchors q) : ℝ) * -((s : ℝ) * (log k / q) / 128) =
      -(↑(256*s : ℕ) * log k) by unfold anchors; push_cast; field_simp; ring,
      exp_neg, exp_nat_mul, exp_log hk, inv_mul_cancel₀ (by positivity)]
  have hd := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg x) hu (anchors q))
      (pow_nonneg hk.le (256*s))
  rw [mul_pow,mul_assoc,hh,mul_one] at hd
  exact_mod_cast hd

theorem density {w : Draw q k m K} (ha : Function.Injective w.1)
    (he : rate q q = log k / q) (h : ¬ThinUnion M w.2)
    (T : Finset (Fin q)) (ht : 1 ≤ #T) (hm : #T ≤ M) (g : Fin q → Fin m) :
    (#((make w ha).allowed T g))^(anchors q) * k^(256 * #T) ≤
      (Fintype.card K)^(anchors q) := by
  have hc : Covered T g w.2 := by
    by_contra hn
    exact h ⟨T,mem_univ _,g,mem_univ _,ht,hm,hn⟩
  apply amplify he
  let P (x) := forbidden (versions T g) (w.2 x)
  have eq : (make w ha).allowed T g = univ.filter (fun x => ¬P x) := by
    ext x
    simp [Masks.allowed,blocked_iff,P]
  rw [eq]
  have hcard : (↑(#(univ.filter P)) : ℝ) + ↑(#(univ.filter fun x => ¬P x)) =
      Fintype.card K := by
    exact_mod_cast (card_filter_add_card_filter_not (s := univ) P).trans card_univ
  unfold Covered at hc
  change _ ≤ (↑(#(univ.filter P)) : ℝ) at hc
  linarith

end Quadratic.MaskProof

end
