import Quadratic.Masks
import ShortRecords.Polynomial.Independent

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic.Counts

variable {X Y K Γ : Type} {N t : ℕ}

theorem avoid [Fintype X] [Nonempty X] (plans : Finset Y) (fail : Y → X → Prop)
    [∀ i, DecidablePred (fail i)]
    (hc : #plans < t) (he : ∀ i ∈ plans, #(univ.filter (fail i)) * t ≤ Fintype.card X) :
    ∃ x, ∀ i ∈ plans, ¬ fail i x := by
  let B i := univ.filter (fail i)
  by_contra! h
  have hs : univ ⊆ plans.biUnion B := by
    intro x _
    obtain ⟨i,hi,hx⟩ := h x
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have hb := (card_le_card hs).trans card_biUnion_le
  have hh := sum_le_sum he
  rw [← sum_mul,sum_const,smul_eq_mul] at hh
  rw [card_univ] at hb
  exact (Nat.mul_lt_mul_of_pos_right hc Fintype.card_pos).not_ge
    ((Nat.mul_le_mul_right t hb).trans hh |>.trans' (le_of_eq (mul_comm _ _)))

/-- Surjectivity makes the prescribed evaluations jointly uniform, even
when the allowed set depends on which trial is being read. -/
theorem independent [Fintype X] [AddCommGroup X] [Field K] [Fintype K]
    (I : Finset Γ) (read : X → Fin N → ↥I → K)
    (ha : ∀ x y, read (x+y) = read x + read y) (hs : Function.Surjective read)
    (A : Finset X) (D : Fin N → Finset K)
    (he : ∀ x ∈ A, ∀ i s, read x i s ∈ D i)
    (hd : ∀ i, (#(D i))^#I * t ≤ (Fintype.card K)^#I) :
    #A * t^N ≤ Fintype.card X := by
  let B := Fintype.piFinset fun i => Fintype.piFinset fun _ : ↥I => D i
  have hb : #B * t^N ≤ Fintype.card (Fin N → ↥I → K) := by
    have hh := prod_le_prod' (s := (univ : Finset (Fin N))) (fun i _ => hd i)
    rw [prod_mul_distrib] at hh
    simpa only [B,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_coe,
      Fintype.card_fin,Fintype.card_fun] using hh
  have hu := ShortRecords.Polynomial.uniform_bound read ha hs A B (fun x hx =>
    Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mpr fun s => he x hx i s)
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Fin N → ↥I → K))
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ hu).trans
    ((le_of_eq (mul_assoc _ _ _)).trans (Nat.mul_le_mul_left _ hb))

end Quadratic.Counts

end
