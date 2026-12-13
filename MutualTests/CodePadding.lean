import MutualTests.Messages
import MutualTests.Padding

/-!
# Exact dimension with an ordinary unlabeled scheme

Each one-hot factor costs at most one additional location. Convert the
core message to unlabeled locations before adding these factors.
-/

open Finset NQT
open TeachingOrders (oneHot mem_oneHot vcDim_oneHot)

namespace MutualTests

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {A B r E : ℕ}
    {C : Finset (Finset α)}

theorem Unlabeled.transport (h : Unlabeled C A) (f : α ≃ β) :
    Unlabeled (relabel f C) A := by
  obtain ⟨D, hD⟩ := h
  refine ⟨fun U => (D (U.map f.symm.toEmbedding)).map f.toEmbedding, fun S y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := exists_of_mem_relabel hy
  obtain ⟨U, hu, hc, he⟩ := hD (S.map f.symm.toEmbedding) x hx
  refine ⟨U.map f.toEmbedding, ?_, by rwa [card_map], ?_⟩
  · have hs := map_subset_map (f := f.toEmbedding) |>.2 hu
    rwa [map_symm_map] at hs
  · have hs := congrArg (Finset.map f.toEmbedding) he
    rw [map_inter, map_inter, map_symm_map] at hs
    have hi : (U.map f.toEmbedding).map f.symm.toEmbedding = U := map_symm_map f.symm U
    change S ∩ (D _).map f.toEmbedding = _
    rw [hi]
    exact hs

theorem Unlabeled.add_one (h : Unlabeled C A) (B : ℕ) :
    Unlabeled (oneHot C B) (A + 1) := by
  obtain ⟨D, hD⟩ := h
  refine ⟨fun U => (D U.toLeft).disjSum U.toRight, fun S y hy => ?_⟩
  obtain ⟨x, hx, i, rfl⟩ := mem_oneHot.1 hy
  obtain ⟨U, hu, hc, he⟩ := hD S.toLeft x hx
  refine ⟨U.disjSum (S.toRight ∩ {i}), disjSum_subset.2 ⟨hu, inter_subset_left⟩, ?_, ?_⟩
  · rw [card_disjSum]
    exact Nat.add_le_add hc ((card_le_card inter_subset_right).trans (card_singleton i).le)
  · apply sum_ext
    · simpa only [toLeft_inter, toLeft_disjSum] using he
    · simp [toRight_inter]

theorem Forces.pad_with_code [Fintype α] (h : ∀ t, Forces C t r B (t * E)) (hB : 2 ≤ B)
    (hu : Unlabeled C A) (s : ℕ) :
    ∃ (n : ℕ) (D : Finset (Finset (Fin n))),
      D.vcDim = C.vcDim + s ∧ Unlabeled D (A + s) ∧
        ∀ t, Forces D t (r + s) B (t * (E + s)) := by
  induction s with
  | zero =>
    let f := Fintype.equivFin α
    exact ⟨_, relabel f C, vcDim_relabel f C, hu.transport f, fun t => (h t).transport f⟩
  | succ s ih =>
    obtain ⟨n, D, hvc, hcode, hD⟩ := ih
    let f := Fintype.equivFin (Fin n ⊕ Fin B)
    refine ⟨_, relabel f (oneHot D B), ?_, ((hcode.add_one B).transport f), ?_⟩
    · rw [vcDim_relabel, vcDim_oneHot (hD 0).nonempty hB, hvc]
      omega
    · intro t
      rw [← add_assoc, ← add_assoc E, Nat.mul_add t (E + s) 1, mul_one]
      exact ((hD t).add_one hB).transport f

end MutualTests
