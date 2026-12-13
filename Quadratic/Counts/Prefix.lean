import Quadratic.Counts.Size
import NearQuadraticTeaching.Prop42
import NearQuadraticTeaching.Counting

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic.Counts

variable {q k m N L u : ℕ}

def lists (k m N : ℕ) :=
  univ.filter fun p : Fin N → Rec k m => Function.Injective p ∧ #(pfx p) ≤ N

/-- Selecting the lowest successful vertices keeps their nonempty
ancestors in the list. -/
theorem select (ok : Rec k m → Prop)
    (ht : ∀ w, ok w → ∀ t, ok (Rec.truncLt t w)) (hc : N < #(univ.filter ok)) :
    ∃ p ∈ lists k m N, ∀ i, p i ≠ Rec.emp ∧ ok (p i) := by
  let S := (univ.filter ok).erase Rec.emp
  have hs : N ≤ #S := by
    have := card_erase_le (s := univ.filter ok) (a := Rec.emp)
    by_cases h : Rec.emp ∈ univ.filter ok
    · have h' := card_erase_add_one h
      unfold S
      omega
    rw [show S = _ from erase_eq_of_notMem h]
    exact hc.le
  obtain ⟨A,ha,hA,hl⟩ := exists_lowest Rec.ht S N hs
  let e : Fin N ≃ ↥A := (Fintype.equivFinOfCardEq ((Fintype.card_coe A).trans hA)).symm
  let p (i : Fin N) := (e i).val
  have hp (i) : p i ≠ Rec.emp ∧ ok (p i) :=
    ⟨(mem_erase.mp (ha (e i).property)).1,
      (mem_filter.mp (mem_of_mem_erase (ha (e i).property))).2⟩
  have hsub : pfx p ⊆ A := by
    intro w hw
    obtain ⟨hne,hw⟩ := mem_erase.mp hw
    obtain ⟨⟨i,t⟩,_,rfl⟩ := mem_image.mp hw
    by_contra hn
    have hm : Rec.truncLt t (p i) ∈ S :=
      mem_erase.mpr ⟨hne,mem_filter.mpr ⟨mem_univ _,ht _ (hp i).2 t⟩⟩
    have he := Rec.truncLt_eq_self_of_ht_le (hl _ (e i).property _ (mem_sdiff.mpr ⟨hm,hn⟩))
    exact hn (he.symm ▸ (e i).property)
  exact ⟨p,mem_filter.mpr ⟨mem_univ _,fun _ _ h => e.injective (Subtype.ext h),
    (card_le_card hsub).trans_eq hA⟩,hp⟩

theorem lists_card (s : Size q k m N L u) : #(lists k m N) ≤ k^(32*N) := by
  have hk := s.kpos
  have hm : 1 ≤ m := s.copies ▸ Nat.one_le_pow _ _ hk
  have hh : lists k m N ⊆ univ.filter (fun p : Fin N → Rec k m => #(pfx p) ≤ N) :=
    fun p hp => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.2⟩
  refine ((card_le_card hh).trans (card_lists_le hk hm N N)).trans ?_
  have hN : N + 1 ≤ k^7 := s.budget ▸ s.succ_pow 6
  have hg : k*m = k^11 := by rw [s.copies]; ring
  refine (Nat.mul_le_mul (Nat.mul_le_mul hN
    (Nat.pow_le_pow_left (Nat.mul_le_mul hN hg.le) N)) (Nat.pow_le_pow_left hN N)).trans ?_
  rw [←pow_add,←pow_mul,←pow_mul,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right hk (by have := s.npos; omega)

end Quadratic.Counts

end
