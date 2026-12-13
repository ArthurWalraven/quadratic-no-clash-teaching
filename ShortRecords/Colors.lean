import ShortRecords.Sizes
import ShortRecords.Independent

open Finset NQT
open scoped Classical

noncomputable section

namespace ShortRecords

variable {q C M R r : ℕ} [NeZero q] {K : Type} [Field K]
  {pass : Test R (versions q)} {F : Fin (versions q) → Cube K r}

def failed (C M : ℕ) (pass : Test R (versions q)) :=
  univ.filter fun χ => ¬ Guard (samples q) C M pass (χ : Key q (versions q) → Fin R)

theorem failed_le (ht : GoodTables q (levels q) (versions q) R r C K pass F)
    (hq : 2 ≤ q) (hu : unitLog q ≤ q) (hc : 0 < C) (hm : High q M) :
    #(failed (q := q) C M pass) * (levels q)^6 ≤
      Fintype.card (Key q (versions q) → Fin R) := by
  let k := levels q
  let J := Fintype.card (Key q (versions q) → Fin R)
  have hk : 2 ≤ k := levels_ge hq
  have hp : 0 < k := by omega
  have hm' : 0 < M := (samples_pos hq).trans_le (high_le hq hu hm)
  obtain ⟨U,hu',hv⟩ := (Report.cover q (versions q) (samples q) M).weaken (Report.small hq hu hm)
  let V := U.filter (Costly C M)
  have hV : #V ≤ k^(100*M) := (card_filter_le _ _).trans hu'
  have sub : failed (q := q) C M pass ⊆ V.biUnion (solutions pass) := by
    intro χ hχ
    have hh := (mem_filter.mp hχ).2
    unfold Guard at hh
    push Not at hh
    obtain ⟨D,h₁,h₂,h₃⟩ := hh
    exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hv D h₁,h₂⟩,mem_filter.mpr ⟨mem_univ _,h₃⟩⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k^(100*M) by positivity)
  calc
    _ ≤ (∑ A ∈ V, #(solutions pass A)) * k^6 * k^(100*M) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le))
    _ ≤ (∑ A ∈ V, #(solutions pass A)) * k^(200*M) := by
      rw [mul_assoc,← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by omega))
    _ ≤ ∑ _A ∈ V, J := by
      rw [sum_mul]
      exact sum_le_sum fun A ha =>
        solutions_bound ht hp (by omega) hc (mem_filter.mp ha).2
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,Nat.mul_comm]
      exact Nat.mul_le_mul_left J hV

def Regular (C : ℕ) (pass : Test R (versions q)) (χ : Key q (versions q) → Fin R) :=
  ∀ M, M ≤ samples q * levels q → High q M → Guard (samples q) C M pass χ

theorem regular_exists (ht : GoodTables q (levels q) (versions q) R r C K pass F)
    (hq : 2 ≤ q) (hu : unitLog q ≤ q) (hc : 0 < C) (hr : 0 < R) :
    ∃ χ, Regular (q := q) C pass χ := by
  let k := levels q
  let D := (range (samples q * k + 1)).filter (High q)
  let J := Fintype.card (Key q (versions q) → Fin R)
  have hk : 2 ≤ k := levels_ge hq
  have hD : #D < k^6 := by
    have he : samples q * k + 1 ≤ k^5 := by
      apply pow_add_one (n := 4) hk
      change k^3*k ≤ k^4
      rw [← pow_succ]
    exact lt_of_le_of_lt ((card_filter_le _ _).trans (by rwa [card_range]))
      (Nat.pow_lt_pow_right hk (by decide : 5 < 6))
  let : NeZero R := ⟨hr.ne'⟩
  have hj : 0 < J := Fintype.card_pos
  let B := D.biUnion fun M => failed (q := q) C M pass
  have hb : #B < #(univ : Finset (Key q (versions q) → Fin R)) := by
    apply Nat.lt_of_mul_lt_mul_right (a := k^6)
    calc
      _ ≤ (∑ M ∈ D, #(failed (q := q) C M pass))*k^6 :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ _M ∈ D, J := by
        rw [sum_mul]
        exact sum_le_sum fun _ hM => failed_le ht hq hu hc (mem_filter.mp hM).2
      _ < _ := by
        rw [sum_const,smul_eq_mul,Nat.mul_comm,card_univ]
        exact Nat.mul_lt_mul_of_pos_left hD hj
  obtain ⟨χ,_,hχ⟩ := exists_mem_notMem_of_card_lt_card hb
  refine ⟨χ,fun M hm hh => ?_⟩
  by_contra hf
  exact hχ <| mem_biUnion.mpr ⟨M,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hm),hh⟩,
    mem_filter.mpr ⟨mem_univ _,hf⟩⟩

end ShortRecords
