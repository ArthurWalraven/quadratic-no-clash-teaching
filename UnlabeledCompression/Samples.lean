import UnlabeledCompression.TableCode

/-!
# Unordered binary sample compression

Samples and messages are finsets. Encoders are functions of the observed sample alone.
The decoder is allowed to be improper and must predict correctly even on examples absent
from the message. There is no order, finiteness or decidability assumption on the domain.
-/

open Finset

namespace UnlabeledCompression

variable {A : Type*} {C : Set (A → Bool)} {k b n : ℕ}

abbrev Sample (A : Type*) := Finset (A × Bool)

def Agrees (f : A → Bool) (S : Sample A) : Prop :=
  ∀ x y, (x, y) ∈ S → f x = y

def Realizable (C : Set (A → Bool)) (S : Sample A) : Prop :=
  ∃ h ∈ C, Agrees h S

abbrev LabeledDecoder (A : Type*) := Sample A → List Bool → A → Bool

/-- On every finite realizable sample, transmit at most `k` of its labeled examples
and a string of length at most `b`, sufficient for agreement on the entire sample. -/
def HasLabeledCompression (C : Set (A → Bool)) (k b : ℕ) : Prop :=
  ∃ (encode : Sample A → Sample A × List Bool) (decode : LabeledDecoder A),
    ∀ S, Realizable C S →
      (encode S).1 ⊆ S ∧ (encode S).1.card ≤ k ∧ (encode S).2.length ≤ b ∧
        Agrees (decode (encode S).1 (encode S).2) S

/-- Transmit only a set of at most `n` locations from the observed sample.
The decoder receives no labels, order, side bits or other sample-dependent input. -/
def HasUnlabeledCompression (C : Set (A → Bool)) (n : ℕ) : Prop :=
  ∃ (encode : Sample A → Finset A) (decode : Finset A → A → Bool),
    ∀ S, Realizable C S →
      (∀ x ∈ encode S, ∃ y, (x, y) ∈ S) ∧ (encode S).card ≤ n ∧ Agrees (decode (encode S)) S

variable [DecidableEq A] {D : LabeledDecoder A}

def labeled (S : Finset A) (h : A → Bool) : Sample A := S.image fun a => (a, h a)

@[simp] theorem mem_labeled {S : Finset A} {h : A → Bool} {x : A} {y : Bool} :
    (x, y) ∈ labeled S h ↔ x ∈ S ∧ h x = y := by
  simp [labeled]

def Works (D : LabeledDecoder A) (C : Set (A → Bool)) (k b : ℕ) : Prop :=
  ∀ S : Finset A, ∀ h ∈ C, ∃ U ⊆ S, U.card ≤ k ∧ ∃ σ : List Bool, σ.length ≤ b ∧
    ∀ x ∈ S, D (labeled U h) σ x = h x

theorem HasLabeledCompression.decoder (H : HasLabeledCompression C k b) :
    ∃ D, Works D C k b := by
  obtain ⟨E, D, he⟩ := H
  refine ⟨D, ?_⟩
  intro S h hh
  have hr : Realizable C (labeled S h) :=
    ⟨h, hh, fun _ _ hxy => (mem_labeled.mp hxy).2⟩
  obtain ⟨hsub, hk, hb, hag⟩ := he _ hr
  let V := (E (labeled S h)).1
  let U := V.image Prod.fst
  have hU : U ⊆ S := by
    intro x hx
    obtain ⟨⟨a, y⟩, ha, rfl⟩ := mem_image.mp hx
    exact (mem_labeled.mp (hsub ha)).1
  have hV : labeled U h = V := by
    ext ⟨x, y⟩
    rw [mem_labeled]
    constructor
    · rintro ⟨hx, rfl⟩
      obtain ⟨⟨a, z⟩, ha, rfl⟩ := mem_image.mp hx
      change (a, h a) ∈ V
      rwa [(mem_labeled.mp (hsub ha)).2]
    · intro hx
      exact ⟨mem_image.mpr ⟨(x, y), hx, rfl⟩, (mem_labeled.mp (hsub hx)).2⟩
  refine ⟨U, hU, card_image_le.trans hk, _, hb, ?_⟩
  intro x hx
  rw [hV]
  exact hag x _ (mem_labeled.mpr ⟨hx, rfl⟩)

/-- Select a single encoder on samples, including when several concepts realize the same data. -/
theorem of_decoder (D : Finset A → A → Bool)
    (H : ∀ S : Finset A, ∀ h ∈ C, ∃ U ⊆ S, U.card ≤ n ∧ ∀ x ∈ S, D U x = h x) :
    HasUnlabeledCompression C n := by
  classical
  have hex : ∀ S : Sample A, ∃ U : Finset A, Realizable C S →
      (∀ x ∈ U, ∃ y, (x, y) ∈ S) ∧ U.card ≤ n ∧ Agrees (D U) S := by
    intro S
    by_cases hr : Realizable C S
    · obtain ⟨h, hh, hag⟩ := hr
      obtain ⟨U, hU, hn, hf⟩ := H (S.image Prod.fst) h hh
      refine ⟨U, fun _ => ⟨?_, hn, ?_⟩⟩
      · intro x hx
        obtain ⟨⟨a, y⟩, ha, rfl⟩ := mem_image.mp (hU hx)
        exact ⟨y, ha⟩
      · intro x y hxy
        exact (hf x (mem_image.mpr ⟨(x, y), hxy, rfl⟩)).trans (hag x y hxy)
    · exact ⟨∅, fun hr' => (hr hr').elim⟩
  obtain ⟨E, hE⟩ := Classical.axiomOfChoice hex
  exact ⟨E, D, hE⟩

/-- Recover labeled locations from zero-based positions in the received sorted list.
Out-of-range positions in unused messages are ignored. -/
def readSlots (xs : List A) (μ : Finset (ℕ × Bool)) : Sample A :=
  μ.biUnion fun p => match xs[p.1]? with
    | none => ∅
    | some x => {(x, p.2)}

theorem encode_slots {I : Type*} (L : I → List A) (P : I → Prop) (h : A → Bool)
    (U : Finset A) (hi : ∀ a ∈ U, ∃ i < n, ∀ c, P c → (L c)[i]? = some a) :
    ∃ μ ⊆ slots n, μ.card ≤ U.card ∧ ∀ c, P c → readSlots (L c) μ = labeled U h := by
  induction U using Finset.induction_on with
  | empty => exact ⟨∅, by simp [readSlots, labeled]⟩
  | @insert a U ha ih =>
    obtain ⟨i, hin, he⟩ := hi a (mem_insert_self ..)
    obtain ⟨μ, hμ, hcard, hread⟩ := ih (fun x hx => hi x (mem_insert_of_mem hx))
    refine ⟨insert (i, h a) μ, insert_subset_iff.mpr ⟨by simp [slots, hin], hμ⟩, ?_, ?_⟩
    · rw [card_insert_of_notMem ha]
      exact (card_insert_le ..).trans (Nat.add_le_add_right hcard 1)
    · intro c hc
      have hr := hread c hc
      unfold readSlots labeled at hr ⊢
      rw [biUnion_insert, image_insert, hr]
      simp [he c hc]

theorem Works.trace_bound (H : Works D C k b) (xs : List A) (hx : xs.length ≤ 85 * (k + b)) :
    (traceTable C xs).card ≤ 2 ^ (10 * (k + b)) := by
  let row := fun m : Message => xs.map (D (readSlots xs m.1) m.2)
  refine (card_le_card ?_).trans ((card_image_le (f := row)).trans (card_messages k b))
  intro w hw
  obtain ⟨h, hh, rfl⟩ := mem_traceTable.mp hw
  obtain ⟨U, hU, hk, σ, hb, hD⟩ := H xs.toFinset h hh
  have hi : ∀ a ∈ U, ∃ i < 85 * (k + b), ∀ _c : Unit, True → xs[i]? = some a := by
    intro a ha
    obtain ⟨i, he⟩ := List.mem_iff_getElem?.mp (List.mem_toFinset.mp (hU ha))
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp he
    exact ⟨i, hlt.trans_le hx, fun _ _ => he⟩
  obtain ⟨μ, hμ, hcard, hread⟩ := encode_slots (fun _ : Unit => xs) (fun _ => True) h U hi
  refine mem_image.mpr ⟨(μ, σ), mem_messages.mpr ⟨⟨hμ, hcard.trans hk⟩, hb⟩, ?_⟩
  change xs.map (D (readSlots xs μ) σ) = xs.map h
  rw [hread () trivial]
  exact List.map_congr_left fun x hx => hD x (List.mem_toFinset.mpr hx)

end UnlabeledCompression
