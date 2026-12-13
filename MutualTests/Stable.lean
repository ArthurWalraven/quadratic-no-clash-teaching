import MutualTests.Nonclashing

/-!
# Stable prediction on full rows

A sample is given by its domain and the subset labeled one. Predictions
are subsets of the ambient domain and need not belong to the concept class.
We require stability only for restrictions of full inputs retaining the
selected locations. Message sizes and side information play no role.
-/

open Finset

namespace MutualTests

variable {α : Type*} [DecidableEq α] {C : Finset (Finset α)}

/-- On each full row the prediction is correct and is unchanged when
restricting to any sample containing the retained locations. -/
def StableOnFull (tests : C → Finset α) (out : Finset α → Finset α → Finset α) : Prop :=
  ∀ x : C, ∀ S, tests x ⊆ S → out S (x.val ∩ S) = x.val

theorem StableOnFull.nonClashing {tests : C → Finset α} {out : Finset α → Finset α → Finset α}
    (h : StableOnFull tests out) : NonClashing tests := by
  intro x y hne he
  let S := tests x ∪ tests y
  have hx := h x S subset_union_left
  have hy := h y S subset_union_right
  exact hne (Subtype.ext (hx.symm.trans ((congrArg (out S) he).trans hy)))

theorem DenseCliques.stable {t r : ℕ} {δ : ℝ} (h : DenseCliques C t r δ)
    (ht : 1 ≤ t) (hδ : δ < 1) (hne : C.Nonempty)
    {tests : C → Finset α} {out : Finset α → Finset α → Finset α} (hs : StableOnFull tests out) :
    (∃ x, r ≤ #(tests x)) ∧ (#{x | #(tests x) < r} : ℝ) ≤ δ * C.card ∧
    (1 - δ) * C.card * r ≤ ((∑ x, #(tests x) : ℕ) : ℝ) := by
  have hn := hs.nonClashing
  exact ⟨h.worst_case ht hδ hne hn, h.few_short ht hn, h.average ht hn⟩

section Messages

variable {M : Type*} {compress : Finset α → Finset α → M} {keep : M → Finset α}

/-- Deleting any one discarded example from a realizable sample preserves
the entire message, including any side information. -/
def DeletionStable (C : Finset (Finset α)) (compress : Finset α → Finset α → M)
    (keep : M → Finset α) : Prop :=
  ∀ x ∈ C, ∀ (S : Finset α), ∀ i ∈ S, i ∉ keep (compress S (x ∩ S)) →
    compress (S.erase i) (x ∩ S.erase i) = compress S (x ∩ S)

theorem DeletionStable.restrict (h : DeletionStable C compress keep)
    {x : Finset α} (hx : x ∈ C) {S D : Finset α}
    (hd : D ⊆ S) (hk : keep (compress S (x ∩ S)) ⊆ D) :
    compress D (x ∩ D) = compress S (x ∩ S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S ⊆ D
    · rw [Subset.antisymm hd he]
    obtain ⟨i, hi, hn⟩ := exists_of_ssubset (show D ⊂ S from ⟨hd, he⟩)
    have hdel := h x hx S i hi (fun hmem => hn (hk hmem))
    exact (ih (S.erase i) (erase_ssubset hi) (subset_erase.2 ⟨hd, hn⟩)
      (by rw [hdel]; exact hk)).trans hdel

variable [Fintype α]

theorem DeletionStable.stableOnFull (h : DeletionStable C compress keep)
    {decode : M → Finset α} (hc : ∀ x ∈ C, decode (compress univ x) = x) :
    StableOnFull (fun x : C => keep (compress univ x.val))
      (fun S L => decode (compress S L)) := by
  intro x S hs
  have he := h.restrict x.property (subset_univ S) (by rwa [inter_univ])
  rw [inter_univ] at he
  exact (congrArg decode he).trans (hc _ x.property)

end Messages

end MutualTests
