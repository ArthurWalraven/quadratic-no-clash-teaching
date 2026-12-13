import NearQuadraticTeaching.Teaching
import NearQuadraticTeaching.Shatter
import NearQuadraticTeaching.Lemma41
import NearQuadraticTeaching.Prop42
import NearQuadraticTeaching.Padding

/-!
# Theorem A: a near-quadratic lower bound for minimum teaching dimension

There are absolute constants `c > 0` and `d₀` such that for every `d ≥ d₀` there is a finite binary
class of VC dimension exactly `d` in which every concept has the same teaching dimension
`r ≥ c d² / ln d`.
-/

open Finset

namespace NQT

/-! ### Choosing the tree -/

theorem prob_union_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) (E F : Set (ι → Bool)) :
    prob p (E ∪ F) ≤ prob p E + prob p F := by
  have h := prob_iUnion_le hp (univ : Finset Bool) (fun b => cond b E F)
  have h2 : (⋃ i ∈ (univ : Finset Bool), cond i E F) = E ∪ F := by
    ext ξ
    simp only [Set.mem_iUnion, mem_univ, exists_true_left, Set.mem_union, Bool.exists_bool,
      cond_false, cond_true]
    tauto
  rw [h2] at h
  simpa [Fintype.sum_bool] using h

theorem log_succ_lt (k : ℕ) (hk : 4 ≤ k) : Nat.log 2 k + 1 < k := by
  have h1 : Nat.log 2 k = Nat.log 2 (k / 2) + 1 :=
    Nat.log_of_one_lt_of_le (by norm_num) (by omega)
  have h2 : Nat.log 2 (k / 2) < k / 2 := Nat.log_lt_self 2 (by omega)
  omega

/-- The cutoff `A ≈ √(k log k)` of Section 5. -/
def cutoff (k : ℕ) : ℕ := Nat.sqrt (k * (Nat.log 2 k + 1)) + 1

theorem cutoff_pos (k : ℕ) : 1 ≤ cutoff k := Nat.succ_pos _

theorem cutoff_le {k : ℕ} (hk : 4 ≤ k) : cutoff k ≤ k := by
  unfold cutoff
  have h1 := log_succ_lt k hk
  have h2 : Nat.sqrt (k * (Nat.log 2 k + 1)) < k :=
    Nat.sqrt_lt.2 (Nat.mul_lt_mul_of_pos_left h1 (by omega))
  omega

/-- **Lemma 4.1 and Proposition 4.2 together**: for large `k` some record tree with `m = k⁵`
versions satisfies the extension hypothesis and has a small answer table. -/
theorem exists_good_tree {k : ℕ} (hk : 173057 ≤ k) :
    ∃ T : Finset (Rec k (k ^ 5)), IsRecTree T ∧ ExtHyp T ∧
      (Qcls T).vcDim ≤ cutoff k + pBound k (cutoff k) := by
  have hA1 := cutoff_pos k
  have hAk := cutoff_le (k := k) (by omega)
  have h1 := prob_not_extHyp_le_quarter (k := k) (A := cutoff k) (by omega) hA1
  have h2 := prob_vc_large_le hk hA1 hAk
  have h3 := prob_union_le (pbit_mem (m := k ^ 5) k (cutoff k))
    {ξ : Rec k (k ^ 5) → Bool | ¬ ExtHyp (treeOf ξ)}
    {ξ : Rec k (k ^ 5) → Bool | cutoff k + pBound k (cutoff k) < (Qcls (treeOf ξ)).vcDim}
  obtain ⟨ξ, hξ⟩ := exists_not_mem_of_prob_lt_one (pbit k (cutoff k)) (E :=
    {ξ : Rec k (k ^ 5) → Bool | ¬ ExtHyp (treeOf ξ)} ∪
    {ξ : Rec k (k ^ 5) → Bool | cutoff k + pBound k (cutoff k) < (Qcls (treeOf ξ)).vcDim})
    (by linarith)
  rw [Set.mem_union, not_or] at hξ
  refine ⟨treeOf ξ, isRecTree_treeOf ξ, ?_, ?_⟩
  · by_contra h
    exact hξ.1 h
  · by_contra h
    exact hξ.2 (not_le.1 h)

/-! ### The numerical bound on the VC dimension -/

theorem V_le {k : ℕ} (hk : 173057 ≤ k) :
    (cutoff k + pBound k (cutoff k) + 2) ^ 2 ≤
      4 * 3115017 ^ 2 * (k * (Nat.log 2 k + 1)) := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Nat.log 2 k + 1 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Nat.sqrt (k * ℓ) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = s + 1 := ⟨_, rfl⟩
  have hcut : cutoff k = A := by
    rw [hA, hs, hℓ]
    rfl
  rw [hcut, ← hℓ]
  have hs1 : s * s ≤ k * ℓ := by
    rw [hs]
    exact Nat.sqrt_le _
  have hs2 : k * ℓ < A * A := by
    rw [hA, hs]
    exact Nat.lt_succ_sqrt _
  have hℓk : ℓ < k := by
    rw [hℓ]
    exact log_succ_lt k (by omega)
  have hℓ1 : 1 ≤ ℓ := by omega
  have hspos : 1 ≤ s := by
    rw [hs]
    exact Nat.sqrt_pos.2 (Nat.mul_pos (by omega) hℓ1)
  have hℓA : ℓ ≤ A := by
    by_contra h
    push Not at h
    have h1 : A * A ≤ ℓ * ℓ := Nat.mul_le_mul h.le h.le
    have h2 : ℓ * ℓ ≤ k * ℓ := Nat.mul_le_mul_right _ hℓk.le
    omega
  have hdivA : ℓ * (k / A) ≤ A := by
    by_contra h
    push Not at h
    have h1 : k / A * A ≤ k := Nat.div_mul_le_self _ _
    have h2 : A * A < ℓ * (k / A) * A := Nat.mul_lt_mul_of_pos_right h (by omega)
    have h3 : ℓ * (k / A) * A = ℓ * (k / A * A) := by ring
    have h4 : ℓ * (k / A * A) ≤ ℓ * k := Nat.mul_le_mul_left _ h1
    have h5 : ℓ * k = k * ℓ := by ring
    omega
  have hp : pBound k A = 6 * ℓ + 1557504 * (ℓ * (k / A)) + 1557504 * ℓ := by
    unfold pBound
    rw [← hℓ]
    ring
  have hV : A + pBound k A + 2 ≤ 3115017 * A := by
    rw [hp]
    omega
  have hA2 : A * A ≤ 4 * (k * ℓ) := by
    have h1 : A ≤ 2 * s := by omega
    calc A * A ≤ (2 * s) * (2 * s) := Nat.mul_le_mul h1 h1
      _ = 4 * (s * s) := by ring
      _ ≤ 4 * (k * ℓ) := Nat.mul_le_mul_left _ hs1
  calc (A + pBound k A + 2) ^ 2 ≤ (3115017 * A) ^ 2 := Nat.pow_le_pow_left hV 2
    _ = 3115017 ^ 2 * (A * A) := by ring
    _ ≤ 3115017 ^ 2 * (4 * (k * ℓ)) := Nat.mul_le_mul_left _ hA2
    _ = 4 * 3115017 ^ 2 * (k * ℓ) := by ring

theorem natlog_le (k : ℕ) (hk : 3 ≤ k) : ((Nat.log 2 k + 1 : ℕ) : ℝ) ≤ 3 * Real.log k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  have h2 : ((2 : ℝ)) ^ Nat.log 2 k ≤ k := by exact_mod_cast h1
  have h3 : (Nat.log 2 k : ℝ) * Real.log 2 ≤ Real.log k := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2
  have h4 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h5 : (1 : ℝ) ≤ Real.log k := by
    rw [Real.le_log_iff_exp_le hk0]
    have := Real.exp_one_lt_d9
    have h3' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h6 : (0 : ℝ) ≤ Nat.log 2 k := Nat.cast_nonneg _
  push_cast
  nlinarith

/-- The absolute constant in the bound `VCdim(X_k)² ≤ C₃ k ln k`. -/
noncomputable def Cthree : ℝ := 12 * 3115017 ^ 2

theorem vc_sq_le {k : ℕ} (hk : 173057 ≤ k) :
    ((cutoff k + pBound k (cutoff k) + 2 : ℕ) : ℝ) ^ 2 ≤ Cthree * k * Real.log k := by
  have h1 := V_le hk
  have h2 := natlog_le k (by omega)
  have h1' : ((cutoff k + pBound k (cutoff k) + 2 : ℕ) : ℝ) ^ 2 ≤
      4 * 3115017 ^ 2 * ((k : ℝ) * ((Nat.log 2 k + 1 : ℕ) : ℝ)) := by exact_mod_cast h1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc ((cutoff k + pBound k (cutoff k) + 2 : ℕ) : ℝ) ^ 2
      ≤ 4 * 3115017 ^ 2 * ((k : ℝ) * ((Nat.log 2 k + 1 : ℕ) : ℝ)) := h1'
    _ ≤ 4 * 3115017 ^ 2 * ((k : ℝ) * (3 * Real.log k)) := by gcongr
    _ = Cthree * k * Real.log k := by
        unfold Cthree
        ring

/-! ### Theorem A -/

/-- **Theorem A.** There are absolute constants `c > 0` and `d₀` such that for every integer
`d ≥ d₀` there exist a finite binary class `𝒞 ⊆ {0,1}ⁿ` and an integer `r` with
`VCdim(𝒞) = d`, `TD(x, 𝒞) = r` for every `x ∈ 𝒞`, and `r ≥ c d² / ln d`. -/
theorem near_quadratic_teaching :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ (n : ℕ) (𝒞 : Finset (Finset (Fin n))) (r : ℕ),
      𝒞.Nonempty ∧ 𝒞.vcDim = d ∧ (∀ x ∈ 𝒞, teachingDim 𝒞 x = r) ∧
        c * (d : ℝ) ^ 2 / Real.log d ≤ r := by
  have hC : 0 < Cthree := by
    unfold Cthree
    positivity
  have hC1 : 1 ≤ Cthree := by
    unfold Cthree
    norm_num
  refine ⟨1 / (2 * Cthree), by positivity, ⌈2 * Cthree * 173058⌉₊ + 3, fun d hd => ?_⟩
  have hd3 : 3 ≤ d := by omega
  have hdR : 2 * Cthree * 173058 ≤ (d : ℝ) := by
    have h1 := Nat.le_ceil (2 * Cthree * 173058)
    have h2 : ((⌈2 * Cthree * 173058⌉₊ : ℕ) : ℝ) ≤ d := by
      exact_mod_cast (by omega : ⌈2 * Cthree * 173058⌉₊ ≤ d)
    linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log d := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hd0]
    have := Real.exp_one_lt_d9
    have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    linarith
  have hLd : L ≤ d := by
    have := Real.log_le_sub_one_of_pos hd0
    rw [hL]
    linarith
  have hden : 0 < 2 * Cthree * L := by positivity
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (d : ℝ) ^ 2 / (2 * Cthree * L) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    positivity
  obtain ⟨k, hk⟩ : ∃ k, k = ⌊X⌋₊ := ⟨_, rfl⟩
  have hkX : (k : ℝ) ≤ X := by
    rw [hk]
    exact Nat.floor_le hX0
  have hXk : X < k + 1 := by
    rw [hk]
    exact Nat.lt_floor_add_one X
  have hXbig : (173058 : ℝ) ≤ X := by
    rw [hX, le_div_iff₀ hden]
    calc 173058 * (2 * Cthree * L) = (2 * Cthree * 173058) * L := by ring
      _ ≤ d * L := mul_le_mul_of_nonneg_right hdR (by linarith)
      _ ≤ d * d := mul_le_mul_of_nonneg_left hLd hd0.le
      _ = (d : ℝ) ^ 2 := by ring
  have hk1 : 173057 ≤ k := by
    have h1 : (173057 : ℝ) < (k : ℝ) + 1 := by linarith
    have h2 : 173057 < k + 1 := by exact_mod_cast h1
    omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hXd : X ≤ (d : ℝ) ^ 2 := by
    rw [hX]
    apply div_le_self (by positivity)
    nlinarith
  have hlogk : Real.log k ≤ 2 * L := by
    have h1 : Real.log k ≤ Real.log ((d : ℝ) ^ 2) := Real.log_le_log hkpos (hkX.trans hXd)
    rw [Real.log_pow] at h1
    push_cast at h1
    rw [hL]
    exact h1
  have hlogk0 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  -- the class
  obtain ⟨T, hT, hE, hV⟩ := exists_good_tree hk1
  obtain ⟨𝒞, h𝒞⟩ : ∃ 𝒞, 𝒞 = cls (m := k ^ 5) T k := ⟨_, rfl⟩
  have h𝒞ne : 𝒞.Nonempty := by
    rw [h𝒞]
    exact ⟨concept T k (Pt.instNonempty (k ^ 5) k).some, mem_cls.2 ⟨_, rfl⟩⟩
  have hr : ∀ x ∈ 𝒞, teachingDim 𝒞 x = k + 1 := by
    intro x hx
    rw [h𝒞] at hx ⊢
    exact teachingDim_cls hT hE le_rfl hx
  have hvc : 𝒞.vcDim ≤ cutoff k + pBound k (cutoff k) + 2 := by
    rw [h𝒞]
    exact (vcDim_cls_le hT le_rfl).trans (by omega)
  have hvcd : 𝒞.vcDim ≤ d := by
    have h1 := vc_sq_le hk1
    have h2 : Cthree * k * Real.log k ≤ (d : ℝ) ^ 2 := by
      calc Cthree * k * Real.log k ≤ Cthree * X * (2 * L) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hkX hC.le) hlogk hlogk0
            exact mul_nonneg hC.le hX0
        _ = (d : ℝ) ^ 2 := by
            rw [hX]
            field_simp
    have h3 : ((cutoff k + pBound k (cutoff k) + 2 : ℕ) : ℝ) ≤ d :=
      (sq_le_sq₀ (Nat.cast_nonneg _) hd0.le).1 (h1.trans h2)
    have h4 : cutoff k + pBound k (cutoff k) + 2 ≤ d := Nat.cast_le.1 h3
    omega
  obtain ⟨n, 𝒟, h𝒟ne, h𝒟vc, h𝒟td⟩ := exists_fin_class 𝒞 h𝒞ne (k + 1) (d - 𝒞.vcDim) hr
  refine ⟨n, 𝒟, k + 1 + (d - 𝒞.vcDim), h𝒟ne, by rw [h𝒟vc]; omega, h𝒟td, ?_⟩
  have hcX : 1 / (2 * Cthree) * (d : ℝ) ^ 2 / Real.log d = X := by
    rw [hX, ← hL]
    field_simp
  rw [hcX]
  have h0 : (0 : ℝ) ≤ ((d - 𝒞.vcDim : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast
  linarith

end NQT
