import NearQuadraticTeaching.Record
import NearQuadraticTeaching.Prob

/-!
# The random record tree (Section 4)

For each record `v` with at least two letters we draw an independent bit `ξ_v`, equal to one with
probability `k ^ (-λ(r(v)))`, where `r(v)` is the last gap of `v`.  A record belongs to the tree
exactly when `ξ_v = 1` for all its prefixes `v` with at least two letters.
-/

open Finset

namespace NQT

variable {k m : ℕ}

open Classical in
/-- The record tree determined by the bits `ξ`. -/
noncomputable def treeOf (ξ : Rec k m → Bool) : Finset (Rec k m) :=
  univ.filter fun w => ∀ t : ℕ, Rec.par (Rec.truncLt t w) ≠ Rec.emp → ξ (Rec.truncLt t w) = true

theorem mem_treeOf {ξ : Rec k m → Bool} {w : Rec k m} :
    w ∈ treeOf ξ ↔ ∀ t : ℕ, Rec.par (Rec.truncLt t w) ≠ Rec.emp → ξ (Rec.truncLt t w) = true := by
  simp [treeOf]

theorem isRecTree_treeOf (ξ : Rec k m → Bool) : IsRecTree (treeOf ξ) where
  small_mem w hw := mem_treeOf.2 fun t ht => absurd (Rec.par_truncLt_eq_emp hw t) ht
  trunc_mem w hw t := mem_treeOf.2 fun s hs => by
    rw [Rec.truncLt_truncLt] at hs ⊢
    exact mem_treeOf.1 hw _ hs

/-- For a nonempty `w` in the tree, the extension `w(h,g)` is in the tree iff its own bit is one. -/
theorem snoc_mem_treeOf_iff {ξ : Rec k m → Bool} {w : Rec k m} {h : ℕ} {g : Fin m}
    (hw : w ∈ treeOf ξ) (hne : w ≠ Rec.emp) (hh : Rec.ht w ≤ h) (hk : h < k) :
    Rec.snoc w h g ∈ treeOf ξ ↔ ξ (Rec.snoc w h g) = true := by
  rw [mem_treeOf]
  constructor
  · intro H
    have := H (h + 1)
    rw [Rec.truncLt_snoc_of_lt hh (Nat.lt_succ_self h), Rec.par_snoc hh hk] at this
    exact this hne
  · intro H t ht
    rcases Nat.lt_or_ge h t with hlt | hle
    · rw [Rec.truncLt_snoc_of_lt hh hlt]
      exact H
    · rw [Rec.truncLt_snoc_of_le hle] at ht ⊢
      exact mem_treeOf.1 hw t ht

/-- The exponent `λ(r)` of (4.1). -/
noncomputable def lam (A r : ℕ) : ℝ :=
  if 1 ≤ r ∧ r ≤ A then 1 / Real.sqrt ((A : ℝ) * r) else 0

theorem lam_nonneg (A r : ℕ) : 0 ≤ lam A r := by
  unfold lam
  split_ifs
  · positivity
  · exact le_rfl

/-- The probability `k ^ (-λ(r(v)))` that the bit `ξ_v` equals one. -/
noncomputable def pbit (k A : ℕ) {m : ℕ} (v : Rec k m) : ℝ :=
  Real.exp (-(lam A (Rec.gap v) * Real.log k))

theorem pbit_pos (k A : ℕ) (v : Rec k m) : 0 < pbit k A v := Real.exp_pos _

theorem pbit_le_one (k A : ℕ) (v : Rec k m) : pbit k A v ≤ 1 := by
  unfold pbit
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg (lam_nonneg _ _) (Real.log_natCast_nonneg k)

theorem pbit_mem (k A : ℕ) (v : Rec k m) : 0 ≤ pbit k A v ∧ pbit k A v ≤ 1 :=
  ⟨(pbit_pos k A v).le, pbit_le_one k A v⟩

theorem prod_pbit (k A : ℕ) (I : Finset (Rec k m)) :
    ∏ v ∈ I, pbit k A v = Real.exp (-((∑ v ∈ I, lam A (Rec.gap v)) * Real.log k)) := by
  unfold pbit
  rw [← Real.exp_sum, Finset.sum_mul, Finset.sum_neg_distrib]

end NQT
