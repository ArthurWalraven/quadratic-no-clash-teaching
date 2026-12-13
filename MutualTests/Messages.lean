import MutualTests.Conditional
import UnlabeledCompression

/-!
# From a finite menu to an ordinary unlabeled scheme

Only the location part of a labeled message is used to read the menu.
The transmitted bits index its predictions. This is an input to the
general factor-87 conversion for unordered samples.
-/

open Finset
open UnlabeledCompression (Sample Realizable HasLabeledCompression
  HasUnlabeledCompression LabeledDecoder labeled mem_labeled)

namespace MutualTests

variable {α : Type*} [DecidableEq α] {C : Finset (Finset α)} {A b : ℕ}

/-- The binary functions represented by a finite set family. -/
def binary (C : Finset (Finset α)) : Set (α → Bool) :=
  {f | ∃ x ∈ C, ∀ i, f i = decide (i ∈ x)}

/-- Equivalent finite-set form of an ordinary unlabeled decoder. -/
def Unlabeled (C : Finset (Finset α)) (A : ℕ) : Prop :=
  ∃ D : Finset α → Finset α, ∀ S : Finset α, ∀ x ∈ C,
    ∃ U ⊆ S, #U ≤ A ∧ S ∩ D U = S ∩ x

private theorem agrees_iff {S x y : Finset α} :
    S ∩ y = S ∩ x ↔ ∀ i ∈ S, (i ∈ y ↔ i ∈ x) := by
  constructor
  · intro h i hi
    simpa [hi] using Finset.ext_iff.1 h i
  · intro h
    ext i
    by_cases hi : i ∈ S
    · simp [hi, h i hi]
    · simp [hi]

theorem Menu.labeled_scheme (h : Menu C A b) : HasLabeledCompression (binary C) A b := by
  classical
  obtain ⟨D, hc, hD⟩ := h
  let e (U : Finset α) : ↥(D U) ↪ (Fin b → Bool) :=
    (Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact hc U)).some
  let code (U : Finset α) (y : ↥(D U)) := List.ofFn (e U y)
  let read (U : Finset α) (s : List Bool) :=
    if h : ∃ y, code U y = s then h.choose.val else ∅
  have he (U) (y : ↥(D U)) : read U (code U y) = y.val := by
    have hex : ∃ z, code U z = code U y := ⟨y, rfl⟩
    rw [show read U (code U y) = _ from dif_pos hex]
    exact congrArg Subtype.val ((e U).injective (List.ofFn_injective hex.choose_spec))
  let decode : LabeledDecoder α := fun V s i => decide (i ∈ read (V.image Prod.fst) s)
  have hex : ∀ L : Sample α, ∃ p : Sample α × List Bool, Realizable (binary C) L →
      p.1 ⊆ L ∧ p.1.card ≤ A ∧ p.2.length ≤ b ∧
        UnlabeledCompression.Agrees (decode p.1 p.2) L := by
    intro L
    by_cases hr : Realizable (binary C) L
    · obtain ⟨f, ⟨x, hx, hf⟩, hag⟩ := hr
      let S := L.image Prod.fst
      obtain ⟨U, hu, hsize, y, hy, heq⟩ := hD S x hx
      let V := labeled U f
      have hv : V ⊆ L := by
        rintro ⟨i, u⟩ hi
        obtain ⟨hU, rfl⟩ := mem_labeled.1 hi
        obtain ⟨⟨j, v⟩, hj, rfl⟩ := mem_image.1 (hu hU)
        change (j, f j) ∈ L
        rwa [hag j v hj]
      have hVU : V.image Prod.fst = U := by simp [V, labeled, image_image, Function.comp_def]
      refine ⟨(V, code U ⟨y, hy⟩), fun _ =>
        ⟨hv, card_image_le.trans hsize, (List.length_ofFn).le, ?_⟩⟩
      intro i v hi
      have him : i ∈ S := mem_image.2 ⟨(i, v), hi, rfl⟩
      have hi' := agrees_iff.1 heq i him
      change decide (i ∈ read (V.image Prod.fst) (code U ⟨y, hy⟩)) = v
      rw [hVU, he, ← hag i v hi, hf]
      simp [hi']
    · exact ⟨(∅, []), fun h => absurd h hr⟩
  obtain ⟨E, hE⟩ := Classical.axiomOfChoice hex
  exact ⟨E, decode, hE⟩

theorem Unlabeled.scheme (h : Unlabeled C A) : HasUnlabeledCompression (binary C) A := by
  obtain ⟨D, hD⟩ := h
  apply UnlabeledCompression.of_decoder (fun U i => decide (i ∈ D U))
  rintro S f ⟨x, hx, hf⟩
  obtain ⟨U, hu, hc, he⟩ := hD S x hx
  refine ⟨U, hu, hc, fun i hi => ?_⟩
  simp [hf i, agrees_iff.1 he i hi]

theorem Unlabeled.mono {B : ℕ} (h : Unlabeled C A) (hab : A ≤ B) : Unlabeled C B := by
  obtain ⟨D, hD⟩ := h
  refine ⟨D, fun S x hx => ?_⟩
  obtain ⟨U, hu, hc, he⟩ := hD S x hx
  exact ⟨U, hu, hc.trans hab, he⟩

variable [Fintype α]

theorem unlabeled_of_scheme (h : HasUnlabeledCompression (binary C) A) : Unlabeled C A := by
  obtain ⟨E, D, he⟩ := h
  refine ⟨fun U => univ.filter (fun i => D U i = true), fun S x hx => ?_⟩
  let f (i : α) := decide (i ∈ x)
  have hr : Realizable (binary C) (labeled S f) := ⟨f, ⟨x, hx, fun _ => rfl⟩,
    fun _ _ h => (mem_labeled.1 h).2⟩
  obtain ⟨hu, hc, hag⟩ := he (labeled S f) hr
  refine ⟨_, ?_, hc, agrees_iff.2 (fun i hi => ?_)⟩
  · intro i hi
    obtain ⟨v, hv⟩ := hu i hi
    exact (mem_labeled.1 hv).1
  · have hbit := hag i (f i) (mem_labeled.2 ⟨hi, rfl⟩)
    simp only [mem_filter, mem_univ, true_and, hbit, f, decide_eq_true_eq]

theorem Menu.unlabeled (h : Menu C A b) : Unlabeled C (87 * (A + b)) :=
  unlabeled_of_scheme (UnlabeledCompression.labeled_to_unlabeled h.labeled_scheme)

end MutualTests
