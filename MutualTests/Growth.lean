import Mathlib

/-!
# An integral estimate for small trace families

Multiply the number of traces on `n` points by `2^n`. Each shattered
subset of size at most `v` contributes at most `2^v` times its weight
`2^(n - |s|)`. The weights sum to `3^n`.
-/

open Finset

namespace MutualTests

variable {α : Type*} [DecidableEq α]

def traces (C : Finset (Finset α)) (D : Finset α) := C.image (fun x => D ∩ x)

private theorem shatters_trace {C : Finset (Finset α)} {D W : Finset α}
    (hw : (traces C D).Shatters W) : W ⊆ D ∧ C.Shatters W := by
  obtain ⟨y, hy, hwy⟩ := hw.exists_superset
  obtain ⟨x, _, rfl⟩ := mem_image.1 hy
  have hd := hwy.trans inter_subset_left
  refine ⟨hd, ?_⟩
  intro t ht
  obtain ⟨u, hu, he⟩ := hw ht
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hu
  rw [← inter_assoc, inter_eq_left.2 hd] at he
  exact ⟨z, hz, he⟩

private theorem sum_weights (D : Finset α) :
    ∑ W ∈ D.powerset, 2 ^ (#D - #W) = 3 ^ #D := by
  have he := prod_add (fun _ : α => 1 : α → ℕ) (fun _ => 2) D
  simp only [prod_const, one_pow, one_mul, show 1 + 2 = 3 by rfl] at he
  rw [he]
  refine sum_congr rfl fun W hw => ?_
  rw [card_sdiff_of_subset (mem_powerset.1 hw)]

private theorem weighted_exact (C : Finset (Finset α)) (D : Finset α) :
    #(traces C D) * 2 ^ #D ≤ 2 ^ C.vcDim * 3 ^ #D := by
  let L := (traces C D).shatterer
  have hs : L ⊆ D.powerset := fun _ h => mem_powerset.2 (shatters_trace (mem_shatterer.1 h)).1
  calc
    _ ≤ #L * 2 ^ #D := Nat.mul_le_mul_right _ (card_le_card_shatterer _)
    _ = ∑ _ ∈ L, 2 ^ #D := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ W ∈ L, 2 ^ C.vcDim * 2 ^ (#D - #W) := by
      refine sum_le_sum fun W hw => ?_
      have hv := (shatters_trace (mem_shatterer.1 hw)).2.card_le_vcDim
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ W ∈ D.powerset, 2 ^ C.vcDim * 2 ^ (#D - #W) := sum_le_sum_of_subset hs
    _ = _ := by rw [← mul_sum, sum_weights]

theorem weighted_traces (C : Finset (Finset α)) (D : Finset α) {n : ℕ} (hn : #D ≤ n) :
    #(traces C D) * 2 ^ n ≤ 2 ^ C.vcDim * 3 ^ n := by
  have h := Nat.mul_le_mul (weighted_exact C D)
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (n - #D))
  rwa [mul_assoc, mul_assoc (2 ^ C.vcDim), ← pow_add, ← pow_add, Nat.add_sub_of_le hn] at h

/-- At `64(v+1)` samples the weighted bound still beats a cubic number of templates. -/
theorem cubic_gap (v : ℕ) (n : ℕ) (hn : n = 64 * (v + 1)) :
    (1 + n ^ 3) * 2 ^ v * 3 ^ n < 4 ^ n := by
  have hn3 : n ^ 3 ≤ 262144 * 8 ^ v := by
    rw [hn, mul_pow]
    have h := Nat.pow_le_pow_left (show v + 1 ≤ 2 ^ v from Nat.lt_two_pow_self) 3
    rw [← pow_mul, mul_comm v 3, pow_mul] at h
    exact Nat.mul_le_mul_left _ h
  have h8 : 1 ≤ 8 ^ v := Nat.one_le_pow _ _ (by decide)
  have hc : (1 + n ^ 3) * 2 ^ v ≤ 262145 ^ (v + 1) := by
    calc
      _ ≤ 262145 * 8 ^ v * 2 ^ v := Nat.mul_le_mul_right _ (by omega)
      _ = 262145 * 16 ^ v := by rw [mul_assoc, ← mul_pow, show 8 * 2 = 16 by decide]
      _ ≤ 262145 * 262145 ^ v := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = _ := (pow_succ' _ _).symm
  refine (Nat.mul_le_mul_right _ hc).trans_lt ?_
  rw [hn, pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_lt_pow_left (by decide) (by omega)

/-- A family with at most `1 + n^3 Π_Q(n)` traces on every sample has
dimension at most `64 (VC(Q) + 1)`. -/
theorem vcDim_of_cubic {β : Type*} [DecidableEq β] (C : Finset (Finset α))
    (Q : Finset (Finset β))
    (h : ∀ (S : Finset α) (q : ℕ), (∀ D : Finset β, #D ≤ #S → #(traces Q D) ≤ q) →
      #(traces C S) ≤ 1 + #S ^ 3 * q) :
    C.vcDim ≤ 64 * (Q.vcDim + 1) := by
  apply Finset.sup_le
  intro W hw
  by_contra! hlarge
  obtain ⟨S, hs, hn⟩ := exists_subset_card_eq hlarge.le
  let n := #S
  have hsh := (mem_shatterer.1 hw).mono_right hs
  have he : traces C S = S.powerset := shatters_iff.1 hsh
  let q := 2 ^ Q.vcDim * 3 ^ n / 2 ^ n
  have hq : q * 2 ^ n ≤ 2 ^ Q.vcDim * 3 ^ n := Nat.div_mul_le_self _ _
  have hu := h S q (fun D hd => (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2
    (weighted_traces Q D hd))
  rw [he, card_powerset] at hu
  have h₀ : 2 ^ n ≤ 2 ^ Q.vcDim * 3 ^ n := by
    exact le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) n)
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  apply (cubic_gap Q.vcDim n hn).not_ge
  calc
    4 ^ n = 2 ^ n * 2 ^ n := Nat.mul_pow 2 2 n
    _ ≤ (1 + n ^ 3 * q) * 2 ^ n := Nat.mul_le_mul_right _ hu
    _ = 2 ^ n + n ^ 3 * (q * 2 ^ n) := by ring
    _ ≤ 2 ^ Q.vcDim * 3 ^ n + n ^ 3 * (2 ^ Q.vcDim * 3 ^ n) :=
      Nat.add_le_add h₀ (Nat.mul_le_mul_left _ hq)
    _ = _ := by ring

end MutualTests
