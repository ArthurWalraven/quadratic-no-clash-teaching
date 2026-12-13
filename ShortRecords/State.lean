import ShortRecords.Interface
import NearQuadraticTeaching.Record

open Finset NQT
open scoped Classical

noncomputable section

namespace ShortRecords

abbrev Step (q : ℕ) := Fin (levels q)
abbrev Word (q m : ℕ) := Rec (levels q) m
abbrev Settled (q m : ℕ) := Word q m × (Fin q → Bool)
abbrev Key (q m : ℕ) := Step q × Settled q m

variable {q m : ℕ} {P R S : Word q m} {i j a : Step q} {b : Fin q} {s t : ℕ}

theorem pos_of_step (i : Step q) : 0 < q := by
  by_contra! h
  have := i.isLt
  simp [levels,Nat.eq_zero_of_le_zero h] at this

def block (i : Step q) : Fin q :=
  ⟨i.val / q, (Nat.div_lt_iff_lt_mul (pos_of_step i)).mpr (by simpa [levels,sq] using i.isLt)⟩

theorem block_mono (h : i ≤ j) : block i ≤ block j :=
  Nat.div_le_div_right (show i.val ≤ j.val from h)

theorem block_lt (h : block i < block j) : i < j :=
  lt_of_not_ge fun he => (not_lt_of_ge (block_mono he)) h

theorem step_between (hl : i ≤ a) (hr : a ≤ j) (he : block i = block j) : block a = block i :=
  le_antisymm ((block_mono hr).trans he.ge) (block_mono hl)

theorem block_gap (he : block i = block j) : j.val - i.val ≤ q := by
  have hc : i.val / q = j.val / q := congrArg Fin.val he
  have h := Nat.div_add_mod i.val q
  rw [hc] at h
  have := Nat.div_add_mod j.val q
  have := Nat.mod_lt j.val (pos_of_step j)
  omega

def occ (P : Word q m) (b : Fin q) := ∃ i, block i = b ∧ P i ≠ none

def later (P : Word q m) (i : Step q) := ∃ j, block j = block i ∧ i < j ∧ P j ≠ none

def visible (P : Word q m) : Word q m := fun i => if later P i then P i else none

def settle (P : Word q m) : Settled q m := (visible P, fun b => decide (occ P b))

def prior (P : Word q m) (t : ℕ) : Settled q m :=
  (fun i => if (block i).val < t then visible P i else none,
   fun b => decide (b.val < t ∧ occ P b))

/-- The state after reading level i, still retaining all current-block letters. -/
def key (P : Word q m) (i : Step q) : Key q m :=
  (i, fun a => if block a < block i then visible P a else if a ≤ i then P a else none,
    (prior P (block i).val).2)

def Adj (P : Word q m) (i j : Step q) :=
  P i ≠ none ∧ P j ≠ none ∧ block i = block j ∧ i < j ∧
    ∀ a, i < a → a < j → P a = none

def First (P : Word q m) (i : Step q) :=
  ∀ a, block a = block i → a < i → P a = none

def multi (P : Word q m) (b : Fin q) := ∃ i, block i = b ∧ visible P i ≠ none

theorem visible_some : visible P i ≠ none ↔ P i ≠ none ∧ later P i := by
  by_cases h : later P i <;> simp [visible,h]

theorem visible_eq (h : later P i) : visible P i = P i := if_pos h

theorem later_of_lt (ha : a < i) (he : block a = block i) (hi : P i ≠ none) : later P a :=
  ⟨i,he.symm,ha,hi⟩

theorem Adj.later (h : Adj P i j) : later P i := later_of_lt h.2.2.2.1 h.2.2.1 h.2.1

theorem Adj.visible (h : Adj P i j) : visible P i ≠ none := visible_some.mpr ⟨h.1,h.later⟩

theorem Adj.unique {j' : Step q} (h : Adj P i j) (h' : Adj P i j') : j = j' := by
  rcases lt_trichotomy j j' with hlt | he | hgt
  · exact (h.2.1 (h'.2.2.2.2 j h.2.2.2.1 hlt)).elim
  · exact he
  · exact (h'.2.1 (h.2.2.2.2 j' h'.2.2.2.1 hgt)).elim

theorem exists_adj (h : visible P i ≠ none) : ∃ j, Adj P i j := by
  obtain ⟨hi,j,hj,hij,hj'⟩ := visible_some.mp h
  let S := univ.filter fun a => i < a ∧ P a ≠ none
  have hm : j ∈ S := mem_filter.mpr ⟨mem_univ _,hij,hj'⟩
  let a := S.min' ⟨j,hm⟩
  obtain ⟨ha,hp⟩ := (mem_filter.mp (S.min'_mem ⟨j,hm⟩)).2
  refine ⟨a,hi,hp,(step_between ha.le (S.min'_le j hm) hj.symm).symm,ha,?_⟩
  intro t ht ht'
  exact Classical.byContradiction fun hn =>
    (not_lt_of_ge (S.min'_le t (mem_filter.mpr ⟨mem_univ _,ht,hn⟩))) ht'

theorem settle_eq : settle P = settle R ↔
    visible P = visible R ∧ ∀ b, occ P b ↔ occ R b := by
  simp [settle,funext_iff]

theorem prior_eq : prior P t = prior R t ↔
    (∀ i, (block i).val < t → visible P i = visible R i) ∧
    (∀ b : Fin q, b.val < t → (occ P b ↔ occ R b)) := by
  simp only [prior, Prod.mk.injEq, funext_iff]
  apply and_congr
  · apply forall_congr'
    intro i
    by_cases h : (block i).val < t <;> simp [h]
  · apply forall_congr'
    intro b
    by_cases h : b.val < t <;> simp [h]

theorem prior_mono (h : prior P t = prior R t) (hst : s ≤ t) :
    prior P s = prior R s := by
  obtain ⟨hv,ho⟩ := prior_eq.mp h
  exact prior_eq.mpr ⟨fun i hi => hv i (hi.trans_le hst),fun b hb => ho b (hb.trans_le hst)⟩

theorem key_eq : key P i = key R i ↔
    prior P (block i).val = prior R (block i).val ∧
      ∀ a, block a = block i → a ≤ i → P a = R a := by
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (Prod.mk.inj h).2
    refine ⟨Prod.ext ?_ h₂,?_⟩
    · funext a
      by_cases ha : block a < block i
      · simpa [prior,ha,show (block a).val < (block i).val from ha] using congrFun h₁ a
      · simp [prior,ha]
    · intro a ha hai
      simpa [ha,hai] using congrFun h₁ a
  · rintro ⟨h₁,h₂⟩
    unfold key
    refine Prod.ext rfl (Prod.ext ?_ (by simp only [h₁]))
    funext a
    by_cases ha : block a < block i
    · simp [ha,(prior_eq.mp h₁).1 a ha]
    · by_cases hai : a ≤ i
      · simp [ha,hai,h₂ a (le_antisymm (block_mono hai) (le_of_not_gt ha)) hai]
      · simp [ha,hai]

theorem key_paid (hi : later P i) (hi' : later R i) :
    key P i = key R i ↔
      (∀ a, a ≤ i → visible P a = visible R a) ∧
      (∀ b, b < block i → (occ P b ↔ occ R b)) := by
  have hv (P : Word q m) (h : later P i) (a : Step q) (ha : a ≤ i) (he : block a = block i) :
      visible P a = P a := by
    obtain ⟨j,hb,hj,hp⟩ := h
    exact visible_eq ⟨j,hb.trans he.symm,ha.trans_lt hj,hp⟩
  rw [key_eq,prior_eq]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    refine ⟨fun a ha => ?_,h₂⟩
    rcases (block_mono ha).lt_or_eq with h|h
    · exact h₁ a h
    · rw [hv P hi a ha h,hv R hi' a ha h,h₃ a h ha]
  · rintro ⟨h₁,h₂⟩
    refine ⟨⟨fun a ha => h₁ a (block_lt ha).le,h₂⟩,fun a h ha => ?_⟩
    rw [← hv P hi a ha h,← hv R hi' a ha h,h₁ a ha]

end ShortRecords
