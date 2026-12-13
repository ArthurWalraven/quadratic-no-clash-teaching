import Mathlib

open Finset
open scoped Classical

namespace TeachingOrders

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Number of elements satisfying a predicate, with classical decidability. -/
noncomputable def tally (P : α → Prop) : ℕ := #{x | P x}

theorem tally_def (P : α → Prop) [DecidablePred P] : tally P = #{x | P x} := by
  unfold tally
  congr

theorem tally_sum (P : α → Prop) : tally P = ∑ x, if P x then 1 else 0 := by
  simp [tally]

theorem tally_mono {P Q : α → Prop} (h : ∀ x, P x → Q x) : tally P ≤ tally Q := by
  apply card_le_card
  intro x hx
  exact mem_filter.2 ⟨mem_univ _, h x (mem_filter.1 hx).2⟩

theorem tally_union (P Q : α → Prop) :
    tally (fun x => P x ∨ Q x) ≤ tally P + tally Q := by
  rw [tally_def, tally_def, tally_def, filter_or]
  exact card_union_le _ _

theorem tally_exists (P : α → β → Prop) :
    tally (fun x => ∃ y, P x y) ≤ ∑ y, tally (fun x => P x y) := by
  have h : ({x | ∃ y, P x y} : Finset α) = univ.biUnion (fun y => {x | P x y}) := by
    ext x
    simp
  rw [tally_def, h]
  exact card_biUnion_le

theorem tally_prod (P : α × β → Prop) :
    tally P = ∑ a, tally (fun b => P (a, b)) := by
  simp only [tally_sum, Fintype.sum_prod_type]

theorem tally_prod' (P : α × β → Prop) :
    tally P = ∑ b, tally (fun a => P (a, b)) := by
  simp only [tally_sum, Fintype.sum_prod_type]
  rw [sum_comm]

end TeachingOrders
