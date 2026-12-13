import NearQuadraticTeaching.Prop42

/-!
# Conditional counting, VC dimension and ordinary compression

Hold the first `A` observed positives in height order. Every remaining
positive is at least as high as the last held one. The restriction on that
upper part can be sent by its index among at most `2^b` possibilities.
Ties are allowed in the height function.
-/

open Finset

namespace MutualTests

variable {α : Type*} [DecidableEq α] {C : Finset (Finset α)} {ht : α → ℕ} {A b : ℕ}

/-- A location set and a menu of at most `2^b` possible predictions per
message. A decoder can use `b` bits to choose from the menu. -/
def Menu (C : Finset (Finset α)) (A b : ℕ) : Prop :=
  ∃ D : Finset α → Finset (Finset α), (∀ U, #(D U) ≤ 2 ^ b) ∧
    ∀ S : Finset α, ∀ x ∈ C, ∃ U ⊆ S, #U ≤ A ∧ ∃ y ∈ D U, S ∩ y = S ∩ x

/-- All restrictions above the last held height, including ties. -/
def remaining (C : Finset (Finset α)) (ht : α → ℕ) (H : Finset α) :=
  (C.filter (fun x => H ⊆ x)).image (fun x => x.filter (fun i => H.sup ht ≤ ht i))

def ConditionalCount (C : Finset (Finset α)) (ht : α → ℕ) (A b : ℕ) : Prop :=
  ∀ H : Finset α, #H = A → #(remaining C ht H) ≤ 2 ^ b

theorem ConditionalCount.vcDim_le (h : ConditionalCount C ht A b) : C.vcDim ≤ A + b := by
  apply Finset.sup_le
  intro S hs
  have hsh := mem_shatterer.1 hs
  by_cases ha : A ≤ #S
  · obtain ⟨H, hh, hc, hlow⟩ := NQT.exists_lowest ht S A ha
    let F := S \ H
    have hu : F.powerset ⊆ (remaining C ht H).image (fun y => F ∩ y) := by
      intro W hw
      have hwf := mem_powerset.1 hw
      have hsub : H ∪ W ⊆ S := union_subset hh (hwf.trans sdiff_subset)
      obtain ⟨x, hx, he⟩ := hsh hsub
      have hv : H ⊆ x := by
        intro a ah
        exact (mem_inter.1 (he.symm ▸ mem_union_left W ah)).2
      refine mem_image.2 ⟨_, mem_image.2 ⟨x, mem_filter.2 ⟨hx, hv⟩, rfl⟩, ?_⟩
      ext i
      constructor
      · intro hi
        obtain ⟨hf, hi⟩ := mem_inter.1 hi
        have hix := mem_inter.2 ⟨(mem_sdiff.1 hf).1, (mem_filter.1 hi).1⟩
        rw [he] at hix
        exact (mem_union.1 hix).resolve_left (mem_sdiff.1 hf).2
      · intro hi
        have hf := hwf hi
        have hix : i ∈ S ∩ x := by rw [he]; exact mem_union_right _ hi
        exact mem_inter.2 ⟨hf, mem_filter.2 ⟨(mem_inter.1 hix).2,
          Finset.sup_le fun a ah => hlow a ah i hf⟩⟩
    have hp := (card_le_card hu).trans (card_image_le.trans (h H hc))
    rw [card_powerset] at hp
    have hf := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 hp
    rw [show #F = #S - #H from card_sdiff_of_subset hh] at hf
    omega
  · omega

theorem ConditionalCount.menu (h : ConditionalCount C ht A b) : Menu C A b := by
  let D (H : Finset α) :=
    if #H = A then (remaining C ht H).image (fun z => H ∪ z) else {H}
  refine ⟨D, ?_, ?_⟩
  · intro H
    by_cases hc : #H = A
    · simpa only [D, if_pos hc] using
        (card_image_le (s := remaining C ht H) (f := fun z => H ∪ z)).trans (h H hc)
    · simpa [D, hc] using (Nat.one_le_two_pow (n := b))
  intro S x hx
  by_cases ha : A ≤ #(S ∩ x)
  · obtain ⟨H, hh, hc, hlow⟩ := NQT.exists_lowest ht (S ∩ x) A ha
    refine ⟨H, hh.trans inter_subset_left, hc.le, ?_⟩
    simp only [D, if_pos hc]
    let Y := x.filter fun i => H.sup ht ≤ ht i
    have hy : Y ∈ remaining C ht H :=
      mem_image.2 ⟨x, mem_filter.2 ⟨hx, hh.trans inter_subset_right⟩, rfl⟩
    refine ⟨H ∪ Y, mem_image_of_mem _ hy, ?_⟩
    apply Subset.antisymm
    · exact inter_subset_inter Subset.rfl (union_subset (hh.trans inter_subset_right)
        (filter_subset _ _))
    intro i hi
    refine mem_inter.2 ⟨(mem_inter.1 hi).1, ?_⟩
    by_cases hin : i ∈ H
    · exact mem_union_left _ hin
    · exact mem_union_right _ (mem_filter.2 ⟨(mem_inter.1 hi).2,
        Finset.sup_le fun a ah => hlow a ah i (mem_sdiff.2 ⟨hi, hin⟩)⟩)
  · have hn : #(S ∩ x) ≠ A := by omega
    exact ⟨S ∩ x, inter_subset_left, by omega, S ∩ x, by simp [D, hn],
      inter_eq_right.2 inter_subset_left⟩

end MutualTests
