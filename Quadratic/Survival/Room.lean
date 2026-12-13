import Quadratic.Law.Tests

open Finset Filter NQT ShortRecords
open scoped Classical

noncomputable section

namespace Quadratic

structure Room (n q m N L M u : ℕ) (K : Type) [Fintype K] : Prop where
  counts : Counts.Size q (levels q) m N L u
  square : q = n^2
  width : M = L*u
  small : M*u ≤ n
  field : Fintype.card K ≤ (levels q)^61

namespace Room

variable {q m n M L N u : ℕ} {K : Type} [Fintype K] (h : Room n q m N L M u K)

include h

theorem upos : 0 < u := by
  have := h.counts.lpos
  by_contra! h₀
  simp [h.counts.group,Nat.eq_zero_of_le_zero h₀] at this

theorem within : u ≤ M := by
  rw [h.width]
  exact Nat.le_mul_of_pos_left u h.counts.lpos

theorem m_le_n : M ≤ n := (Nat.le_mul_of_pos_right _ h.upos).trans h.small

theorem m_le_q : M ≤ q := by
  have hn := h.upos.trans_le (h.within.trans h.m_le_n)
  rw [h.square]
  exact h.m_le_n.trans (le_self_pow₀ hn (by decide))

theorem nsize : N ≤ 2^(6*u) := by
  rw [h.counts.budget,mul_comm 6,pow_mul]
  exact Nat.pow_le_pow_left h.counts.bits _

theorem fsize : Fintype.card (Fin L → K) ≤ 2^(61*M) := by
  rw [Fintype.card_fun,Fintype.card_fin,h.width]
  refine (Nat.pow_le_pow_left (h.field.trans (Nat.pow_le_pow_left h.counts.bits _)) _).trans_eq ?_
  rw [←pow_mul,←pow_mul]
  congr 1
  ring

theorem osize : m + 1 ≤ 2^(11*u) := by
  rw [h.counts.copies]
  exact (h.counts.succ_pow 10).trans (by
    rw [mul_comm 11 u,pow_mul]
    exact Nat.pow_le_pow_left h.counts.bits _)

theorem lsize : Fintype.card (Slot (levels q) m) ≤ 2^(12*u) := by
  simp only [Slot,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  rw [h.counts.copies,←pow_succ']
  exact (h.counts.succ_pow 11).trans (by
    rw [mul_comm 12 u,pow_mul]
    exact Nat.pow_le_pow_left h.counts.bits _)

end Room

theorem polylog (n : ℕ) (hn : 2^64 ≤ n) : width n * bits n ≤ n := by
  have hb (t : ℕ) (ht : 64 ≤ t) : 2*(4*t)^4 ≤ 2^t := by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      have h := Nat.pow_le_pow_left (by omega : 8*(4*(t+1)) ≤ 9*(4*t)) 4
      rw [mul_pow 8,mul_pow 9] at h
      rw [pow_succ 2 t]
      omega
  have hd : 64 ≤ Nat.clog 2 n := by
    have := Nat.clog_mono_right 2 hn
    rwa [Nat.clog_pow _ _ (by decide)] at this
  have hu : bits n ≤ 4 * Nat.clog 2 n := by
    apply Nat.clog_le_of_le_pow
    rw [mul_comm 4,pow_mul,depth,←pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  rw [width,←pow_succ]
  refine (Nat.pow_le_pow_left hu _).trans ?_
  exact Nat.le_of_mul_le_mul_left ((hb _ hd).trans (pow_clog (by omega : 2 ≤ n))) (by decide)

end Quadratic

end
