import ShortRecords.Interface

open Finset Filter
open scoped Classical

noncomputable section

namespace ShortRecords

/-- A message consists of up to n sampled locations and an index of at most b bits. -/
def Packet {I α β : Type} (f : I → α → β) (n b : ℕ) : Prop :=
  ∃ D : Finset α → Finset (α → β), (∀ U, #(D U) ≤ 2^b) ∧
    ∀ θ (S : Finset α), ∃ U ⊆ S, #U ≤ n ∧ ∃ y ∈ D U, ∀ i ∈ S, y i = f θ i

end ShortRecords
