import Quadratic.Counts.Union
import NearQuadraticTeaching.Finite

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic.Counts

structure Size (q k m N L u : ℕ) : Prop where
  two : 2 ≤ k
  copies : m = k^10
  levels : q ≤ k
  fit : anchors q ≤ k
  budget : N = k^6
  bits : k ≤ 2^u
  group : L = u^2
  small : L ≤ k

variable {q k m N L u : ℕ} {Γ : Type} [Fintype Γ]

def names (q : ℕ) (Γ : Type) [Fintype Γ] := univ.filter fun I : Finset Γ => #I = anchors q

namespace Size

variable (s : Size q k m N L u)

include s

theorem kpos : 0 < k := by have := s.two; omega

theorem npos : 0 < N := by rw [s.budget]; exact pow_pos s.kpos _

theorem lpos : 0 < L := by
  rw [s.group]
  apply pow_pos
  by_contra! h
  have hh := s.bits
  rw [Nat.eq_zero_of_le_zero h,pow_zero] at hh
  have := s.two
  omega

theorem succ_pow (d : ℕ) : k^d + 1 ≤ k^(d+1) := by
  have hk := s.two
  have hp := Nat.one_le_pow d k s.kpos
  rw [pow_succ]
  nlinarith

theorem names_card (hΓ : Fintype.card Γ ≤ k^(k^4)) : #(names q Γ) ≤ k^N := by
  have h : names q Γ ⊆ univ.filter (fun I : Finset Γ => #I ≤ anchors q) :=
    fun I hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.le⟩
  refine ((card_le_card h).trans (card_filter_card_le (anchors q))).trans ?_
  refine (Nat.pow_le_pow_left ((Nat.add_le_add_right hΓ 1).trans (s.succ_pow _)) _).trans ?_
  rw [←pow_mul,s.budget]
  apply Nat.pow_le_pow_right s.kpos
  exact (Nat.mul_le_mul (s.succ_pow 4) s.fit).trans_eq (pow_succ k 5).symm

end Size

end Quadratic.Counts

end
