import Quadratic.Masks
import ShortRecords.Table.Uniform

/-!
# Affine collisions under independent exposure of codes

We sample the codes with replacement. This keeps the next argument uniform
even after fixing all earlier arguments. Injectivity will be a separate event.
-/

open Finset ShortRecords.Table
open scoped Classical

noncomputable section

namespace Quadratic.MaskProof

variable {K I : Type} [Field K] {B s : ℕ}

def badInputs (H : Finset (K × K)) (Y : Finset K) : Finset K :=
  ((H ×ˢ H).image fun t => (t.2.2 - t.1.2) / (t.1.1 - t.2.1)) ∪
  ((H ×ˢ Y).image fun t => (t.2 - t.1.2) / t.1.1)

theorem card_badInputs {H : Finset (K × K)} {Y : Finset K}
    (hH : #H = B) (hY : #Y ≤ s*B) :
    #(badInputs H Y) ≤ B^2 * (s + 1) := by
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_product, card_product, hH]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hY) _).trans_eq (by ring)

def output (H : Finset (K × K)) (x : K) := H.image (fun f => affine f x)

theorem card_fresh {H : Finset (K × K)} {Y : Finset K} {x : K}
    (hH : ∀ f ∈ H, f.1 ≠ 0) (hx : x ∉ badInputs H Y) :
    #(output H x ∪ Y) = #H + #Y := by
  have inj : Set.InjOn (fun f => affine f x) H := by
    intro f hf g hg he
    change affine f x = affine g x at he
    unfold affine at he
    by_cases h : f.1 = g.1
    · exact Prod.ext h (by rw [h] at he; exact add_left_cancel he)
    · exfalso
      apply hx
      exact mem_union.mpr (.inl (mem_image.mpr ⟨(f,g), mem_product.mpr ⟨hf,hg⟩,
        (div_eq_iff (sub_ne_zero.mpr h)).mpr (by dsimp; linear_combination -he)⟩))
  have hd : Disjoint (output H x) Y := by
    apply disjoint_left.mpr
    intro y hy hY
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
    apply hx
    exact mem_union.mpr (.inr (mem_image.mpr ⟨(f,affine f x), mem_product.mpr ⟨hf,hY⟩,
      (div_eq_iff (hH f hf)).mpr (by dsimp [affine]; ring)⟩))
  rw [card_union_of_disjoint hd, output, card_image_of_injOn inj]

variable [Fintype K]

theorem avg_fresh {H : Finset (K × K)} {Y : Finset K}
    (hH : #H = B) (hY : #Y ≤ s*B) (hn : ∀ f ∈ H, f.1 ≠ 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) :
    avg (fun x => ρ ^ #(output H x ∪ Y)) ≤
      ((B : ℝ)^2 * (s + 1) / Fintype.card K + ρ^B) * ρ ^ #Y := by
  have hu : pr (fun x => x ∈ badInputs H Y) ≤
      (B : ℝ)^2 * (s + 1) / Fintype.card K := by
    rw [pr_card, filter_mem_eq_inter, univ_inter]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_badInputs hH hY) (by positivity)
  refine le_trans (b := avg (fun x =>
    ((if x ∈ badInputs H Y then 1 else 0) + ρ^B) * ρ^#Y)) ?_ ?_
  · apply avg_le
    intro x
    by_cases hx : x ∈ badInputs H Y
    · rw [if_pos hx]
      have h := pow_le_pow_of_le_one hρ hr
        (card_le_card (subset_union_right (s₁ := output H x) (s₂ := Y)))
      exact h.trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))
    rw [if_neg hx, zero_add, card_fresh hn hx, hH, pow_add]
  rw [avg_mul', avg_add, avg_const]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply add_le_add_left
  refine le_trans (b := pr (fun x => x ∈ badInputs H Y)) (le_of_eq ?_) hu
  exact avg_congr fun x => by by_cases h : x ∈ badInputs H Y <;> simp [h]

end Quadratic.MaskProof

end
