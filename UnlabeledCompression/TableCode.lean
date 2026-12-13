import UnlabeledCompression.Projection

/-!
# A simultaneous interpretation of trace tables

We request every message on each sufficiently large set of reachable tables.
All lengths can share one coloring, and the requests are finite even if `A` is infinite.
-/

open Finset
open scoped Classical

namespace UnlabeledCompression

noncomputable section

variable {A : Type*} {C : Set (A → Bool)} {h : A → Bool} {xs us : List A}
  {t s k b : ℕ} {p : List Bool} {F : Table}

/-- The distinct rows of `C` on a list of locations. -/
def traceTable (C : Set (A → Bool)) (xs : List A) : Table :=
  (upTo univ xs.length).filter fun w => ∃ g ∈ C, xs.map g = w

@[simp] theorem mem_traceTable {w : List Bool} :
    w ∈ traceTable C xs ↔ ∃ g ∈ C, xs.map g = w := by
  refine ⟨fun hw => (mem_filter.mp hw).2, ?_⟩
  rintro ⟨g, hg, rfl⟩
  exact mem_filter.mpr ⟨by simp, g, hg, rfl⟩

def Reserved (F : Table) : Prop := ∃ w ∈ F, Alternates true w

def projectTable (p : List Bool) (c : List Pick) (F : Table) : Table :=
  F.image (project p c)

theorem Blocks.project_table (B : Blocks h t p xs us) (c : List Pick) :
    projectTable p c (traceTable C xs) = traceTable C (project p c xs) := by
  ext w
  rw [projectTable, mem_image, mem_traceTable]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨g, hg, rfl⟩ := mem_traceTable.mp hv
    exact ⟨g, hg, (B.project_map c g).symm⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨xs.map g, mem_traceTable.mpr ⟨g, hg, rfl⟩, B.project_map c g⟩

def available (t : ℕ) (p : List Bool) (F : Table) : Finset (List Pick) :=
  (choices t).filter fun c => ¬Reserved (projectTable p c F)

def reachable (t : ℕ) (p : List Bool) (F : Table) : Finset Table :=
  (available t p F).image fun c => projectTable p c F

private theorem reserved_bound (B : Blocks h t p xs us) (C : Set (A → Bool)) :
    ((choices t).filter fun c => Reserved (projectTable p c (traceTable C xs))).card ≤
      (traceTable C xs).card * 2 ^ t := by
  let bad := fun w => (choices t).filter fun c => Alternates true (project p c w)
  refine (card_le_card ?_).trans (card_biUnion_le_card_mul (traceTable C xs) bad (2 ^ t) ?_)
  · intro c hc
    obtain ⟨hc, w, hw, ha⟩ := mem_filter.mp hc
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    exact mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨hc, ha⟩⟩
  · intro w hw
    obtain ⟨g, -, rfl⟩ := mem_traceTable.mp hw
    exact B.alternating_count g true

private theorem available_bound (B : Blocks h t p xs us) (hw : xs.map h ∈ F) :
    (available t p F).card ≤ (reachable t p F).card * F.card := by
  have hinj : Set.InjOn (fun c => project p c (xs.map h)) ↑(available t p F) :=
    B.injective.mono (show ↑(available t p F) ⊆ (↑(choices t) : Set (List Pick)) from
      fun _ hc => (mem_filter.mp hc).1)
  rw [← card_image_iff.mpr hinj]
  refine (card_le_card ?_).trans (card_biUnion_le_card_mul (reachable t p F) id F.card ?_)
  · intro w h
    obtain ⟨c, hc, rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨projectTable p c F, mem_image.mpr ⟨c, hc, rfl⟩,
      mem_image.mpr ⟨xs.map _, hw, rfl⟩⟩
  · intro G hG
    obtain ⟨c, -, rfl⟩ := mem_image.mp hG
    exact card_image_le

theorem Blocks.reachable_lower (B : Blocks h (28 * s) p xs us) (hh : h ∈ C) (hs : 0 < s)
    (hF : (traceTable C xs).card ≤ 2 ^ (10 * s)) :
    2 ^ (31 * s) ≤ (reachable (28 * s) p (traceTable C xs)).card := by
  have hb := (reserved_bound B C).trans (Nat.mul_le_mul_right _ hF)
  have hg := (available_bound B (mem_traceTable.mpr ⟨h, hh, rfl⟩)).trans
    (Nat.mul_le_mul_left _ hF)
  unfold available at hg
  have he := card_filter_add_card_filter_not (s := choices (28 * s))
    (fun c => Reserved (projectTable p c (traceTable C xs)))
  rw [card_choices] at he
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ (10 * s) from Nat.pow_pos (by decide))
  have := choice_budget hs
  omega

/-- An interpretation is fixed before seeing the sample, its labels or the domain.
It takes just the received trace table to an indexed labeled message with side bits. -/
def IsCode (k b : ℕ) (decode : Table → Message) : Prop :=
  ∀ p : List Bool, p.length ≤ 85 * (k + b) → ∀ F ∈ tables (k + b),
    2 ^ (31 * (k + b)) ≤ (reachable (28 * (k + b)) p F).card →
    ∀ m ∈ messages k b, ∃ c ∈ choices (28 * (k + b)),
      ¬Reserved (projectTable p c F) ∧ decode (projectTable p c F) = m

theorem exists_code (hs : 0 < k + b) : ∃ decode, IsCode k b decode := by
  let s := k + b
  let data := (upTo (univ : Finset Bool) (85 * s) ×ˢ tables s) ×ˢ messages k b
  let raw := data.image fun q => (reachable (28 * s) q.1.1 q.1.2, q.2)
  let req := raw.filter fun q => 2 ^ (31 * s) ≤ q.1.card
  have hr : req.card < 2 ^ (2 ^ (19 * s)) := by
    refine lt_of_le_of_lt ((card_filter_le ..).trans card_image_le) ?_
    simp only [data, card_product]
    exact request_count hs
  have size : ∀ q ∈ req, q.2 ∈ messages k b ∧ (messages k b).card * 2 ^ (19 * s) ≤ q.1.card := by
    intro q hq
    obtain ⟨hraw, hcard⟩ := mem_filter.mp hq
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hraw
    refine ⟨(mem_product.mp hd).2, le_trans ?_ hcard⟩
    refine (Nat.mul_le_mul_right _ (card_messages k b)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold s; omega)
  obtain ⟨decode, hdecode⟩ := exists_coloring _ (messages_nonempty k b) req hr size
  refine ⟨decode, ?_⟩
  intro p hp F hF hreach m hm
  have hreq : (reachable (28 * s) p F, m) ∈ req := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨((p, F), m), ?_, rfl⟩, hreach⟩
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_upTo.mpr ⟨hp, fun _ _ => mem_univ _⟩, hF⟩, hm⟩
  obtain ⟨G, hG, he⟩ := hdecode _ hreq
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hG
  exact ⟨c, (mem_filter.mp hc).1, (mem_filter.mp hc).2, he⟩

end
end UnlabeledCompression
