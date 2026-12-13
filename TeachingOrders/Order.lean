import TeachingOrders.Count

open Finset

namespace TeachingOrders

section Counts

variable {α β : Type*} [Fintype α] [DecidableEq β]

theorem boundSum {B u : ℕ} (f : α → ℕ) (h : ∀ a, B * f a ≤ u) :
    B * ∑ a, f a ≤ Fintype.card α * u := by
  rw [mul_sum]
  simpa only [sum_const, card_univ, smul_eq_mul] using
    sum_le_sum (s := univ) (fun a _ => h a)

theorem filter_card_eq_tally (f : α → β) (hf : Function.Injective f)
    (P : β → Prop) [DecidablePred P] :
    #((univ.image f).filter P) = tally (fun x => P (f x)) := by
  rw [filter_image, card_image_of_injective _ hf, tally_def]

theorem tally_subtype (C : Finset β) (P : β → Prop) [DecidablePred P] :
    tally (fun x : C => P x.val) = #(C.filter P) := by
  have he : univ.image (fun x : C => x.val) = C := by ext; simp
  rw [← filter_card_eq_tally _ Subtype.val_injective, he]

end Counts

end TeachingOrders
