import NearQuadraticTeaching.Record

/-!
# Windows of records

Auxiliary record lemmas for Section 4.2: the window `P_{[c,t)}`, concatenations `w · u`, and the
behaviour of heights, parents and last gaps under these operations.
-/

open Finset

namespace NQT

namespace Rec

variable {k m : ℕ}

/-- The window `P_{[c,t)}`: the prefix below `t` of the suffix of `P` at the cut `c`. -/
def win (c t : ℕ) (P : Rec k m) : Rec k m := truncLt t (truncGe c P)

@[simp] theorem win_apply (c t : ℕ) (P : Rec k m) (i : Fin k) :
    win c t P i = if (i : ℕ) < t then (if c ≤ (i : ℕ) then P i else none) else none := rfl

theorem truncLt_win (s c t : ℕ) (P : Rec k m) : truncLt s (win c t P) = win c (min s t) P :=
  truncLt_truncLt s t _

theorem truncGe_win {c c' : ℕ} (h : c ≤ c') (t : ℕ) (P : Rec k m) :
    truncGe c' (win c t P) = win c' t P := by
  funext i
  simp only [truncGe_apply, win_apply]
  by_cases h1 : c' ≤ (i : ℕ) <;> by_cases h2 : (i : ℕ) < t <;> simp [h1, h2]
  intro h3; omega

theorem win_eq_none_of_lt {c t : ℕ} {P : Rec k m} {i : Fin k} (hi : (i : ℕ) < c) :
    win c t P i = none := by
  simp only [win_apply]
  split_ifs <;> first | rfl | omega

theorem win_eq_none_of_eq_none {c t : ℕ} {P : Rec k m} {i : Fin k} (hi : P i = none) :
    win c t P i = none := by
  simp only [win_apply]
  split_ifs <;> first | rfl | exact hi

theorem win_k (c : ℕ) (P : Rec k m) : win c k P = truncGe c P := by
  funext i
  simp [win_apply, i.2]

theorem ne_emp_iff {w : Rec k m} : w ≠ emp ↔ ∃ i : Fin k, w i ≠ none := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    exact h (funext hne)
  · rintro ⟨i, hi⟩ rfl
    exact hi rfl

/-- If `z` is nonempty and supported on levels `≥ t`, then `t < ht z`. -/
theorem lt_ht_of_supp {z : Rec k m} {t : ℕ} (hz : z ≠ emp)
    (hs : ∀ i : Fin k, (i : ℕ) < t → z i = none) : t < ht z := by
  obtain ⟨i, hi⟩ := ne_emp_iff.1 hz
  have h1 := lt_ht hi
  have h2 : t ≤ (i : ℕ) := by
    by_contra hlt
    exact hi (hs i (by omega))
  omega

theorem ht_merge {w z : Rec k m} {t : ℕ} (hz : z ≠ emp)
    (hs : ∀ i : Fin k, (i : ℕ) < t → z i = none) : ht (merge t w z) = ht z := by
  have hlt := lt_ht_of_supp hz hs
  apply le_antisymm
  · refine ht_le_iff.2 fun i hi => ?_
    simp only [merge_apply]
    rw [if_neg (by omega)]
    exact eq_none_of_ht_le le_rfl hi
  · obtain ⟨i, hi, hne⟩ := exists_top hz
    have h2 : t ≤ (i : ℕ) := by
      by_contra hlt'
      exact hne (hs i (by omega))
    have : merge t w z i ≠ none := by
      simp only [merge_apply]
      rw [if_neg (by omega)]
      exact hne
    have := lt_ht this
    omega

theorem truncLt_merge {w z : Rec k m} {s t : ℕ} (hts : t ≤ s) :
    truncLt s (merge t w z) = merge t w (truncLt s z) := by
  funext i
  simp only [truncLt_apply, merge_apply]
  by_cases h1 : (i : ℕ) < t
  · have : (i : ℕ) < s := by omega
    simp [h1, this]
  · simp [h1]

theorem par_ne_emp_imp_ne_emp {z : Rec k m} (h : par z ≠ emp) : z ≠ emp := by
  rintro rfl
  exact h par_emp

theorem par_supp {z : Rec k m} {t : ℕ} (hs : ∀ i : Fin k, (i : ℕ) < t → z i = none) :
    ∀ i : Fin k, (i : ℕ) < t → par z i = none := by
  intro i hi
  unfold par
  simp only [truncLt_apply]
  split_ifs
  · exact hs i hi
  · rfl

theorem par_merge {w z : Rec k m} {t : ℕ} (hz : par z ≠ emp)
    (hs : ∀ i : Fin k, (i : ℕ) < t → z i = none) : par (merge t w z) = merge t w (par z) := by
  have hz' := par_ne_emp_imp_ne_emp hz
  have h1 : t < ht (par z) := lt_ht_of_supp hz (par_supp hs)
  have h2 := ht_par_lt hz'
  unfold par
  rw [ht_merge hz' hs, truncLt_merge (by omega)]

theorem gap_pos {z : Rec k m} (hz : par z ≠ emp) : 1 ≤ gap z := by
  unfold gap
  rw [if_neg hz]
  have := ht_par_lt (par_ne_emp_imp_ne_emp hz)
  omega

theorem gap_eq {z : Rec k m} (hz : par z ≠ emp) : gap z = ht z - ht (par z) := by
  unfold gap
  rw [if_neg hz]

theorem gap_merge {w z : Rec k m} {t : ℕ} (hz : par z ≠ emp)
    (hs : ∀ i : Fin k, (i : ℕ) < t → z i = none) : gap (merge t w z) = gap z := by
  have hz' := par_ne_emp_imp_ne_emp hz
  have hp : par (merge t w z) = merge t w (par z) := par_merge hz hs
  have hh : ht (merge t w (par z)) = ht (par z) := ht_merge hz (par_supp hs)
  have hne : merge t w (par z) ≠ emp := by
    intro he
    rw [he, ht_emp] at hh
    exact hz (ht_eq_zero.1 hh.symm)
  unfold gap
  rw [hp, if_neg hne, if_neg hz, hh, ht_merge hz' hs]

theorem par_ne_emp_of_two {v : Rec k m} {i j : Fin k} (hij : (i : ℕ) < (j : ℕ))
    (hi : v i ≠ none) (hj : v j ≠ none) : par v ≠ emp := by
  intro h
  rw [par_eq_emp_iff] at h
  have := lt_ht hj
  exact hi (h i (by omega))

/-- A record with a single letter has no proper nonempty prefix. -/
theorem truncLt_eq_self_of_par_emp {u : Rec k m} {t : ℕ} (hp : par u = emp)
    (hne : truncLt t u ≠ emp) : truncLt t u = u := by
  obtain ⟨i, hi⟩ := ne_emp_iff.1 hne
  simp only [truncLt_apply] at hi
  have hit : (i : ℕ) < t := by
    by_contra h
    rw [if_neg h] at hi
    exact hi rfl
  rw [if_pos hit] at hi
  rw [par_eq_emp_iff] at hp
  have h1 : ¬ ((i : ℕ) + 1 < ht u) := fun h => hi (hp i h)
  exact truncLt_of_ht_le (by omega)

/-- A prefix is determined by its height. -/
theorem truncLt_ht_truncLt (t : ℕ) (Z : Rec k m) : truncLt (ht (truncLt t Z)) Z = truncLt t Z := by
  funext i
  simp only [truncLt_apply]
  by_cases h1 : (i : ℕ) < ht (truncLt t Z)
  · have h2 := ht_truncLt_le t Z
    rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]
    have := eq_none_of_ht_le (w := truncLt t Z) le_rfl (i := i) (by omega)
    simp only [truncLt_apply] at this
    exact this.symm

/-- Concatenations `w · u` determine `w` and `u`, provided each `u` avoids the top level of the
other `w`. -/
theorem merge_inj {w₁ w₂ u₁ u₂ : Rec k m} (hw₁ : w₁ ≠ emp) (hw₂ : w₂ ≠ emp)
    (hs₁ : ∀ i : Fin k, (i : ℕ) < ht w₁ → u₁ i = none)
    (hs₂ : ∀ i : Fin k, (i : ℕ) < ht w₂ → u₂ i = none)
    (ha₁ : ∀ i : Fin k, (i : ℕ) + 1 = ht w₂ → u₁ i = none)
    (ha₂ : ∀ i : Fin k, (i : ℕ) + 1 = ht w₁ → u₂ i = none)
    (h : merge (ht w₁) w₁ u₁ = merge (ht w₂) w₂ u₂) : w₁ = w₂ ∧ u₁ = u₂ := by
  have key : ∀ {w₁ w₂ u₁ u₂ : Rec k m}, w₂ ≠ emp →
      (∀ i : Fin k, (i : ℕ) + 1 = ht w₂ → u₁ i = none) →
      merge (ht w₁) w₁ u₁ = merge (ht w₂) w₂ u₂ → ht w₂ ≤ ht w₁ := by
    intro w₁ w₂ u₁ u₂ hw₂ ha₁ h
    by_contra hlt
    obtain ⟨i, hi, hne⟩ := exists_top hw₂
    have := congrFun h i
    simp only [merge_apply] at this
    rw [if_neg (by omega), if_pos (by omega), ha₁ i hi] at this
    exact hne this.symm
  have hb : ht w₁ = ht w₂ := le_antisymm (key hw₁ ha₂ h.symm) (key hw₂ ha₁ h)
  constructor
  · funext i
    by_cases hi : (i : ℕ) < ht w₁
    · have := congrFun h i
      simp only [merge_apply] at this
      rwa [if_pos hi, if_pos (by omega)] at this
    · rw [eq_none_of_ht_le le_rfl (by omega : ht w₁ ≤ (i : ℕ)),
        eq_none_of_ht_le le_rfl (by omega : ht w₂ ≤ (i : ℕ))]
  · funext i
    by_cases hi : (i : ℕ) < ht w₁
    · rw [hs₁ i hi, hs₂ i (by omega)]
    · have := congrFun h i
      simp only [merge_apply] at this
      rwa [if_neg hi, if_neg (by omega)] at this

end Rec

end NQT
