import Mathlib

/-!
# Records

A *record* is a word `(i₁,g₁)⋯(i_L,g_L)` with strictly increasing levels `i_j` and versions
`g_j ∈ [m]`.  We represent it as a function `Fin k → Option (Fin m)`: at each level there is either
no letter or a version.  Levels are `0`-indexed here, so the level `i : Fin k` corresponds to the
level `i + 1` of the paper; the *height* `ht w` is the paper's `ℓ(w)` (zero for the empty record).
-/

open Finset

namespace NQT

/-- A record: at each level `i < k` either no letter, or a version `g : Fin m`. -/
abbrev Rec (k m : ℕ) : Type := Fin k → Option (Fin m)

namespace Rec

variable {k m : ℕ}

/-- The empty record `∅`. -/
def emp : Rec k m := fun _ => none

/-- The height `ℓ(w)`: one more than the top (0-indexed) level of `w`, and `0` for `∅`. -/
def ht (w : Rec k m) : ℕ := (univ.filter (fun i => w i ≠ none)).sup (fun i => (i : ℕ) + 1)

/-- The prefix of `w` consisting of the letters at levels `< t`. -/
def truncLt (t : ℕ) (w : Rec k m) : Rec k m := fun i => if (i : ℕ) < t then w i else none

/-- The suffix of `w` consisting of the letters at levels `≥ t`. -/
def truncGe (t : ℕ) (w : Rec k m) : Rec k m := fun i => if t ≤ (i : ℕ) then w i else none

/-- The word that agrees with `w` below level `t` and with `P` from level `t` on.
For `ht w ≤ t` this is the concatenation `w · P_{≥ t}`. -/
def merge (t : ℕ) (w P : Rec k m) : Rec k m := fun i => if (i : ℕ) < t then w i else P i

/-- Append (or overwrite) the letter `(h, g)`. -/
def snoc (w : Rec k m) (h : ℕ) (g : Fin m) : Rec k m :=
  fun i => if (i : ℕ) = h then some g else w i

/-- The parent of `w`: remove the top letter. -/
def par (w : Rec k m) : Rec k m := truncLt (ht w - 1) w

/-- The last gap `r(w)`: the difference between the last two levels of `w`
(and `0` if `w` has fewer than two letters). -/
def gap (w : Rec k m) : ℕ := if par w = emp then 0 else ht w - ht (par w)

theorem ht_le_iff {w : Rec k m} {t : ℕ} : ht w ≤ t ↔ ∀ i : Fin k, t ≤ (i : ℕ) → w i = none := by
  unfold ht
  rw [Finset.sup_le_iff]
  constructor
  · intro h i hi
    by_contra hne
    have := h i (by simp [hne])
    omega
  · intro h i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    by_contra hlt
    exact hi (h i (by omega))

theorem lt_ht {w : Rec k m} {i : Fin k} (h : w i ≠ none) : (i : ℕ) < ht w := by
  by_contra hlt
  exact h (ht_le_iff.1 le_rfl i (by omega))

theorem eq_none_of_ht_le {w : Rec k m} {t : ℕ} (h : ht w ≤ t) {i : Fin k} (hi : t ≤ (i : ℕ)) :
    w i = none := ht_le_iff.1 h i hi

theorem ht_le_k (w : Rec k m) : ht w ≤ k :=
  ht_le_iff.2 fun i hi => absurd i.2 (by omega)

@[simp] theorem ht_emp : ht (emp : Rec k m) = 0 :=
  Nat.le_zero.1 (ht_le_iff.2 fun _ _ => rfl)

theorem ht_eq_zero {w : Rec k m} : ht w = 0 ↔ w = emp := by
  constructor
  · intro h
    funext i
    exact ht_le_iff.1 h.le i (Nat.zero_le _)
  · rintro rfl
    exact ht_emp

theorem ht_pos {w : Rec k m} (h : w ≠ emp) : 0 < ht w :=
  Nat.pos_of_ne_zero fun h0 => h (ht_eq_zero.1 h0)

theorem exists_top {w : Rec k m} (h : w ≠ emp) : ∃ i : Fin k, (i : ℕ) + 1 = ht w ∧ w i ≠ none := by
  have hpos := ht_pos h
  have hne : (univ.filter (fun i => w i ≠ none)).Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    simp [ht, hem] at hpos
  obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun i => (i : ℕ) + 1)
  exact ⟨i, hsup.symm, (mem_filter.1 hi).2⟩

@[simp] theorem truncLt_apply (t : ℕ) (w : Rec k m) (i : Fin k) :
    truncLt t w i = if (i : ℕ) < t then w i else none := rfl

@[simp] theorem truncGe_apply (t : ℕ) (w : Rec k m) (i : Fin k) :
    truncGe t w i = if t ≤ (i : ℕ) then w i else none := rfl

@[simp] theorem merge_apply (t : ℕ) (w P : Rec k m) (i : Fin k) :
    merge t w P i = if (i : ℕ) < t then w i else P i := rfl

@[simp] theorem snoc_apply (w : Rec k m) (h : ℕ) (g : Fin m) (i : Fin k) :
    snoc w h g i = if (i : ℕ) = h then some g else w i := rfl

@[simp] theorem emp_apply (i : Fin k) : (emp : Rec k m) i = none := rfl

theorem truncLt_of_ht_le {w : Rec k m} {t : ℕ} (h : ht w ≤ t) : truncLt t w = w := by
  funext i
  simp only [truncLt_apply]
  split_ifs with hi
  · rfl
  · exact (eq_none_of_ht_le h (by omega)).symm

theorem ht_truncLt_le (t : ℕ) (w : Rec k m) : ht (truncLt t w) ≤ t :=
  ht_le_iff.2 fun i hi => by simp [truncLt_apply, Nat.not_lt.2 hi]

theorem ht_truncLt_le_ht (t : ℕ) (w : Rec k m) : ht (truncLt t w) ≤ ht w :=
  ht_le_iff.2 fun i hi => by
    simp only [truncLt_apply]
    split_ifs
    · exact eq_none_of_ht_le le_rfl hi
    · rfl

@[simp] theorem truncLt_emp (t : ℕ) : truncLt t (emp : Rec k m) = emp := by
  funext i; simp

theorem truncLt_truncLt (s t : ℕ) (w : Rec k m) :
    truncLt s (truncLt t w) = truncLt (min s t) w := by
  funext i
  simp only [truncLt_apply]
  by_cases h1 : (i : ℕ) < s <;> by_cases h2 : (i : ℕ) < t <;> simp [h1, h2]

theorem ht_snoc {w : Rec k m} {h : ℕ} {g : Fin m} (hw : ht w ≤ h) (hk : h < k) :
    ht (snoc w h g) = h + 1 := by
  apply le_antisymm
  · refine ht_le_iff.2 fun i hi => ?_
    simp only [snoc_apply]
    rw [if_neg (by omega)]
    exact eq_none_of_ht_le hw (by omega)
  · have : snoc w h g ⟨h, hk⟩ ≠ none := by simp
    exact lt_ht this

theorem snoc_ne_emp {w : Rec k m} {h : ℕ} {g : Fin m} (hk : h < k) : snoc w h g ≠ emp := by
  intro he
  have := congrFun he ⟨h, hk⟩
  simp at this

theorem truncLt_snoc_of_le {w : Rec k m} {h t : ℕ} {g : Fin m} (ht' : t ≤ h) :
    truncLt t (snoc w h g) = truncLt t w := by
  funext i
  simp only [truncLt_apply, snoc_apply]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

theorem par_snoc {w : Rec k m} {h : ℕ} {g : Fin m} (hw : ht w ≤ h) (hk : h < k) :
    par (snoc w h g) = w := by
  unfold par
  rw [ht_snoc hw hk, Nat.add_sub_cancel, truncLt_snoc_of_le le_rfl, truncLt_of_ht_le hw]

theorem gap_snoc {w : Rec k m} {h : ℕ} {g : Fin m} (hw : ht w ≤ h) (hk : h < k)
    (hne : w ≠ emp) : gap (snoc w h g) = h + 1 - ht w := by
  unfold gap
  rw [par_snoc hw hk, if_neg hne, ht_snoc hw hk]

theorem par_eq_emp_of_ht_le_one {w : Rec k m} (h : ht w ≤ 1) : par w = emp := by
  unfold par
  rw [← ht_eq_zero]
  have := ht_truncLt_le (ht w - 1) w
  omega

@[simp] theorem par_emp : par (emp : Rec k m) = emp := by
  simp [par]

theorem ht_par_lt {w : Rec k m} (h : w ≠ emp) : ht (par w) < ht w := by
  have := ht_truncLt_le (ht w - 1) w
  have := ht_pos h
  unfold par
  omega

theorem merge_emp_of_ht_le {w : Rec k m} {t : ℕ} (h : ht w ≤ t) : merge t w emp = w := by
  funext i
  simp only [merge_apply, emp_apply]
  split_ifs with hi
  · rfl
  · exact (eq_none_of_ht_le h (by omega)).symm

theorem merge_of_ht_le {w P : Rec k m} {t : ℕ} (hw : ht w ≤ t) (hP : ht P ≤ t) :
    merge t w P = w := by
  funext i
  simp only [merge_apply]
  split_ifs with hi
  · rfl
  · rw [eq_none_of_ht_le hw (by omega), eq_none_of_ht_le hP (by omega)]

theorem snoc_merge {w P : Rec k m} {t h : ℕ} {g : Fin m} (hth : t ≤ h) :
    snoc (merge t w P) h g = merge t w (snoc P h g) := by
  funext i
  simp only [merge_apply, snoc_apply]
  by_cases h1 : (i : ℕ) = h
  · have : ¬ (i : ℕ) < t := by omega
    simp [h1]
    omega
  · simp [h1]

theorem truncLt_merge_snoc {w P : Rec k m} {t h : ℕ} {g : Fin m} (hth : t ≤ h)
    (hP : ht P ≤ h) : truncLt h (merge t w (snoc P h g)) = merge t w P := by
  funext i
  simp only [merge_apply, snoc_apply, truncLt_apply]
  by_cases h1 : (i : ℕ) < h
  · have : ¬ (i : ℕ) = h := by omega
    simp [h1, this]
  · have h2 : ¬ (i : ℕ) < t := by omega
    simp [h1, h2, eq_none_of_ht_le hP (by omega : h ≤ (i : ℕ))]


theorem par_eq_emp_iff {w : Rec k m} :
    par w = emp ↔ ∀ i : Fin k, (i : ℕ) + 1 < ht w → w i = none := by
  unfold par
  constructor
  · intro h i hi
    have := congrFun h i
    simp only [truncLt_apply, emp_apply] at this
    rwa [if_pos (by omega)] at this
  · intro h
    funext i
    simp only [truncLt_apply, emp_apply]
    split_ifs with hi
    · exact h i (by omega)
    · rfl

theorem par_truncLt_eq_emp {w : Rec k m} (h : par w = emp) (t : ℕ) : par (truncLt t w) = emp := by
  rw [par_eq_emp_iff] at h ⊢
  intro i hi
  have := ht_truncLt_le_ht t w
  simp only [truncLt_apply]
  split_ifs
  · exact h i (by omega)
  · rfl

theorem truncLt_snoc_of_lt {w : Rec k m} {h t : ℕ} {g : Fin m} (hw : ht w ≤ h) (hlt : h < t) :
    truncLt t (snoc w h g) = snoc w h g := by
  funext i
  simp only [truncLt_apply, snoc_apply]
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · omega
  · exact (eq_none_of_ht_le hw (by omega)).symm

theorem snoc_injective_of_ht_le {w w' : Rec k m} {h : ℕ} {g g' : Fin m} (hw : ht w ≤ h)
    (hw' : ht w' ≤ h) (hk : h < k) (he : snoc w h g = snoc w' h g') : w = w' ∧ g = g' := by
  constructor
  · rw [← par_snoc (g := g) hw hk, ← par_snoc (g := g') hw' hk, he]
  · have := congrFun he ⟨h, hk⟩
    simpa using this

end Rec

/-- A *record tree*: a prefix-closed set of records containing all records with at most one
letter. -/
structure IsRecTree {k m : ℕ} (T : Finset (Rec k m)) : Prop where
  /-- records with at most one letter belong to the tree -/
  small_mem : ∀ w : Rec k m, Rec.par w = Rec.emp → w ∈ T
  /-- the tree is closed under taking prefixes -/
  trunc_mem : ∀ w ∈ T, ∀ t : ℕ, Rec.truncLt t w ∈ T

namespace IsRecTree

variable {k m : ℕ} {T : Finset (Rec k m)}

theorem emp_mem (hT : IsRecTree T) : (Rec.emp : Rec k m) ∈ T :=
  hT.small_mem _ Rec.par_emp

theorem snoc_emp_mem (hT : IsRecTree T) {h : ℕ} (hk : h < k) (g : Fin m) :
    Rec.snoc (Rec.emp : Rec k m) h g ∈ T :=
  hT.small_mem _ (Rec.par_snoc (by simp) hk)

end IsRecTree

end NQT
