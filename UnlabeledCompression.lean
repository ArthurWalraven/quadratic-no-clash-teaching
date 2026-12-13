import UnlabeledCompression.Runs
import UnlabeledCompression.Samples
import Mathlib.SetTheory.Cardinal.Order

/-!
# Labeled to unlabeled sample compression at constant cost

For any binary class on any domain, a scheme retaining at most `k` labeled examples
and at most `b` bits yields a scheme retaining at most `87 * (k + b)` unlabeled
locations and no side information. See `UnlabeledCompression.labeled_to_unlabeled`.
-/

open Finset
open scoped Classical

namespace UnlabeledCompression

variable {A : Type*} {C : Set (A → Bool)} {h : A → Bool} {D : LabeledDecoder A}
  {k b : ℕ} {code : Table → Message}

section Ordered

variable [LinearOrder A]

/-- On the sorted received locations, the trace table distinguishes the two decoding rules. -/
noncomputable def recover (C : Set (A → Bool)) (D : LabeledDecoder A)
    (code : Table → Message) (xs : List A) : A → Bool :=
  if Reserved (traceTable C xs) then parity false xs
  else D (readSlots xs (code (traceTable C xs)).1) (code (traceTable C xs)).2

private theorem recover_blocks (H : Works D C k b) (hs : 0 < k + b) (I : IsCode k b code)
    (hh : h ∈ C) {p : List Bool} {xs us : List A} (B : Blocks h (28 * (k + b)) p xs us)
    (hu : us.length ≤ k) {σ : List Bool} (hσ : σ.length ≤ b) :
    ∃ ys : List A, ys.Sublist xs ∧ ys.length ≤ 57 * (k + b) ∧
      recover C D code ys = D (labeled us.toFinset h) σ := by
  obtain ⟨hl, hp⟩ := B.lengths
  have hx : xs.length ≤ 85 * (k + b) := by omega
  have hi : ∀ a ∈ us.toFinset, ∃ i < 85 * (k + b),
      ∀ c ∈ choices (28 * (k + b)), (project p c xs)[i]? = some a := by
    intro a ha
    obtain ⟨i, hi, he⟩ := B.fixed_index (List.mem_toFinset.mp ha)
    exact ⟨i, hi.trans_le hx, he⟩
  obtain ⟨μ, hμ, hcard, hread⟩ :=
    encode_slots (fun c => project p c xs) (fun c => c ∈ choices (28 * (k + b))) h us.toFinset hi
  have hm : (μ, σ) ∈ messages k b :=
    mem_messages.mpr ⟨⟨hμ, hcard.trans (us.toFinset_card_le.trans hu)⟩, hσ⟩
  have hcount := H.trace_bound xs hx
  have hF : traceTable C xs ∈ tables (k + b) := by
    refine mem_tables hcount ?_
    intro w hw
    obtain ⟨g, -, rfl⟩ := mem_traceTable.mp hw
    simpa using hx
  obtain ⟨c, hc, hr, he⟩ :=
    I p (by omega) _ hF (B.reachable_lower hh hs hcount) _ hm
  rw [B.project_table] at hr he
  refine ⟨project p c xs, B.project_sublist c, ?_, ?_⟩
  · rw [B.project_length hc]
    omega
  · rw [recover, if_neg hr, he]
    exact congrArg (fun S => D S σ) (hread c hc)

private theorem recover_sample (H : Works D C k b) (hs : 0 < k + b) (I : IsCode k b code)
    (S : Finset A) (hh : h ∈ C) :
    ∃ ys : List A, ys.Pairwise (· < ·) ∧ (∀ x ∈ ys, x ∈ S) ∧ ys.length ≤ 87 * (k + b) ∧
      ∀ x ∈ S, recover C D code ys x = h x := by
  let ts := changes h false (S.sort (· ≤ ·))
  have hsub : ts.Sublist S.sort := changes_sublist ..
  have hts := S.sortedLT_sort.pairwise.sublist hsub
  have hmem (x) (hx : x ∈ ts) : x ∈ S := (mem_sort _).mp (hsub.subset hx)
  have halt : Alternates true (ts.map h) := by
    simpa [ts] using changes_alternate h false (S.sort (· ≤ ·))
  by_cases hshort : ts.length ≤ 87 * (k + b)
  · refine ⟨ts, hts, hmem, hshort, ?_⟩
    have hr : Reserved (traceTable C ts) :=
      ⟨ts.map h, mem_traceTable.mpr ⟨h, hh, rfl⟩, halt⟩
    rw [recover, if_pos hr]
    exact fun x hx => parity_changes h false S.sortedLT_sort.pairwise x ((mem_sort _).mpr hx)
  · obtain ⟨U, hU, hk, σ, hb, hD⟩ := H S h hh
    have hu : U.sort.length ≤ k := by simpa using hk
    obtain ⟨p, xs, B, ho, hm⟩ :=
      extract_blocks h (28 * (k + b)) ts U.sort true hts U.sortedLT_sort.pairwise halt (by omega)
    obtain ⟨ys, hy, hl, he⟩ := recover_blocks H hs I hh B hu hb
    refine ⟨ys, ho.sublist hy, ?_, by omega, ?_⟩
    · intro x hx
      exact (hm x (hy.subset hx)).elim (hmem x) (fun h => hU ((mem_sort _).mp h))
    · rw [he, sort_toFinset]
      exact hD

private theorem ordered_conversion (H : Works D C k b) :
    HasUnlabeledCompression C (87 * (k + b)) := by
  by_cases hs : 0 < k + b
  · obtain ⟨code, I⟩ := exists_code hs
    apply of_decoder (fun U => recover C D code U.sort)
    intro S h hh
    obtain ⟨ys, ho, hm, hl, he⟩ := recover_sample H hs I S hh
    refine ⟨ys.toFinset, fun x hx => hm x (List.mem_toFinset.mp hx), ys.toFinset_card_le.trans hl, ?_⟩
    have hy : ys.toFinset.sort = ys :=
      (List.toFinset_sort _ ho.nodup).mpr (ho.imp fun h => h.le)
    rw [hy]
    exact he
  · apply of_decoder (fun _ => D ∅ [])
    intro S h hh
    obtain ⟨U, -, hk, σ, hb, hD⟩ := H S h hh
    have hU : U = ∅ := card_eq_zero.mp (by omega)
    have hσ : σ = [] := List.length_eq_zero_iff.mp (by omega)
    refine ⟨∅, empty_subset _, by simp, ?_⟩
    simpa only [hU, hσ, labeled, image_empty] using hD

end Ordered

/-- Convert unordered labeled compression with variable-length binary side information
to unordered unlabeled compression with no side information, on an arbitrary domain. -/
theorem labeled_to_unlabeled (H : HasLabeledCompression C k b) :
    HasUnlabeledCompression C (87 * (k + b)) := by
  obtain ⟨order, _⟩ := exists_wellFoundedLT A
  obtain ⟨D, hD⟩ := H.decoder
  exact ordered_conversion hD

#print axioms labeled_to_unlabeled

end UnlabeledCompression
