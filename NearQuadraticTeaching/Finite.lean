import Mathlib

/-!
# A counting lemma for small subsets
-/

open Finset

namespace NQT

/-- The number of subsets of size at most `n` of a finite type `α` is at most `(|α| + 1) ^ n`. -/
theorem card_filter_card_le {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) :
    (univ.filter fun F : Finset α => F.card ≤ n).card ≤ (Fintype.card α + 1) ^ n := by
  have hsub : (univ.filter fun F : Finset α => F.card ≤ n) ⊆
      (range (n + 1)).biUnion fun s => powersetCard s (univ : Finset α) := by
    intro F hF
    simp only [mem_filter, mem_univ, true_and] at hF
    simp only [mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and]
    exact ⟨F.card, by omega, rfl⟩
  calc (univ.filter fun F : Finset α => F.card ≤ n).card
      ≤ ((range (n + 1)).biUnion fun s => powersetCard s (univ : Finset α)).card :=
        card_le_card hsub
    _ ≤ ∑ s ∈ range (n + 1), (powersetCard s (univ : Finset α)).card := card_biUnion_le
    _ = ∑ s ∈ range (n + 1), (Fintype.card α).choose s := by
        simp [card_powersetCard]
    _ ≤ ∑ s ∈ range (n + 1), Fintype.card α ^ s * 1 ^ (n - s) * n.choose s := by
        refine sum_le_sum fun s hs => ?_
        have hpos : 1 ≤ n.choose s := Nat.choose_pos (by simpa [Nat.lt_succ_iff] using hs)
        calc (Fintype.card α).choose s ≤ Fintype.card α ^ s := Nat.choose_le_pow _ _
          _ = Fintype.card α ^ s * 1 ^ (n - s) * 1 := by simp
          _ ≤ Fintype.card α ^ s * 1 ^ (n - s) * n.choose s := Nat.mul_le_mul_left _ hpos
    _ = (Fintype.card α + 1) ^ n := (add_pow _ _ _).symm

end NQT
