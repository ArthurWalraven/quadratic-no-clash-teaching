import NearQuadraticTeaching.Construction
import NearQuadraticTeaching.RandomTree
import NearQuadraticTeaching.Finite

/-!
# Lemma 4.1: the random tree satisfies the extension hypothesis
-/

open Finset

namespace NQT

variable {k m : ℕ}

/-! ### Auxiliary counting and summation lemmas -/

/-- If at most `t` elements of `F` have `γ ≤ t`, for every `t`, and `f` is antitone on `[1, ∞)`,
then `∑_{w ∈ F} f (γ w) ≤ ∑_{j=1}^{|F|} f j`. -/
theorem sum_le_sum_Icc_of_count {α : Type*} [DecidableEq α] (f : ℕ → ℝ)
    (hf : ∀ a b, 1 ≤ a → a ≤ b → f b ≤ f a) (γ : α → ℕ) :
    ∀ (n : ℕ) (F : Finset α), F.card = n → (∀ t, (F.filter fun w => γ w ≤ t).card ≤ t) →
      ∑ w ∈ F, f (γ w) ≤ ∑ j ∈ Icc 1 n, f j := by
  intro n
  induction n with
  | zero =>
    intro F hF _
    rw [card_eq_zero] at hF
    simp [hF]
  | succ n ih =>
    intro F hF hc
    have hne : F.Nonempty := card_pos.1 (by omega)
    obtain ⟨w, hw, hmax⟩ := F.exists_max_image γ hne
    have hγ : n + 1 ≤ γ w := by
      have := hc (γ w)
      rw [filter_true_of_mem (fun x hx => hmax x hx)] at this
      omega
    rw [← Finset.add_sum_erase F _ hw, Finset.sum_Icc_succ_top (by omega), add_comm]
    have h1 := ih (F.erase w) (by rw [card_erase_of_mem hw, hF]; rfl)
      (fun t => (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (hc t))
    have h2 : f (γ w) ≤ f (n + 1) := hf (n + 1) (γ w) (by omega) hγ
    exact add_le_add h1 h2

theorem lam_antitone (A : ℕ) : ∀ a b, 1 ≤ a → a ≤ b → lam A b ≤ lam A a := by
  intro a b ha hab
  unfold lam
  by_cases hb : b ≤ A
  · rw [if_pos ⟨by omega, hb⟩, if_pos ⟨ha, by omega⟩]
    have hA : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    apply one_div_le_one_div_of_le
    · exact Real.sqrt_pos.2 (mul_pos hA ha')
    · apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hab) hA.le
  · rw [if_neg (by omega)]
    split_ifs
    · positivity
    · exact le_rfl

theorem sum_inv_sqrt_le (n : ℕ) : ∑ j ∈ Icc 1 n, 1 / Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have ha : (0 : ℝ) < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have hb : (0 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have ha2 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) + 1 := by
      rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have hb2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
    have key : 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt (n : ℝ) := by
      rw [div_le_iff₀ ha]
      nlinarith [sq_nonneg (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ))]
    linarith

theorem sum_lam_le_two (A n : ℕ) : ∑ j ∈ Icc 1 n, lam A j ≤ 2 := by
  have h1 : ∑ j ∈ Icc 1 n, lam A j ≤ ∑ j ∈ Icc 1 A, 1 / Real.sqrt ((A : ℝ) * j) := by
    unfold lam
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [mem_filter, mem_Icc] at hj ⊢
      omega
    · intros
      positivity
  rcases Nat.eq_zero_or_pos A with hA | hA
  · subst hA
    simp at h1
    linarith
  · have hA' : (0 : ℝ) < Real.sqrt (A : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hA)
    have h2 : ∑ j ∈ Icc 1 A, 1 / Real.sqrt ((A : ℝ) * j) =
        (1 / Real.sqrt (A : ℝ)) * ∑ j ∈ Icc 1 A, 1 / Real.sqrt (j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.sqrt_mul (by positivity)]
      field_simp
    have h3 := sum_inv_sqrt_le A
    have h4 : (1 / Real.sqrt (A : ℝ)) * ∑ j ∈ Icc 1 A, 1 / Real.sqrt (j : ℝ) ≤
        (1 / Real.sqrt (A : ℝ)) * (2 * Real.sqrt A) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : (1 / Real.sqrt (A : ℝ)) * (2 * Real.sqrt A) = 2 := by
      field_simp
    linarith

theorem prob_empty' {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    prob p (∅ : Set (ι → Bool)) = 0 := by
  unfold prob
  simp

/-! ### The probability of one bad event -/

/-- For a fixed level `h` and a fixed formal family `F` satisfying the counting condition, the
probability that no version `g` has all its new bits equal to one is at most `exp (-m / k²)`. -/
theorem prob_event_le {k m A : ℕ} (hk : 1 ≤ k) {h : ℕ} (hh : h < k) (F : Finset (Rec k m))
    (hF : ∀ w ∈ F, w ≠ Rec.emp ∧ Rec.ht w ≤ h)
    (hc : ∀ t : ℕ, (F.filter fun w => h + 1 - Rec.ht w ≤ t).card ≤ t) :
    prob (pbit k A) {ξ : Rec k m → Bool | ∀ g : Fin m, ∃ w ∈ F, ξ (Rec.snoc w h g) = false} ≤
      Real.exp (-((m : ℝ) / (k : ℝ) ^ 2)) := by
  classical
  have hset : {ξ : Rec k m → Bool | ∀ g : Fin m, ∃ w ∈ F, ξ (Rec.snoc w h g) = false} =
      {ξ | ∀ g ∈ (univ : Finset (Fin m)),
        ∃ v ∈ F.image (fun w => Rec.snoc w h g), ξ v = false} := by
    ext ξ
    simp
  have hdisj : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      fun g => F.image (fun w => Rec.snoc w h g) := by
    intro g _ g' _ hne
    refine Finset.disjoint_left.2 fun v hv hv' => hne ?_
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨w', _, he⟩ := Finset.mem_image.1 hv'
    have := congrFun he ⟨h, hh⟩
    simpa using this.symm
  rw [hset, prob_forall_exists_false _ _ _ hdisj]
  have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_natCast_nonneg k
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hprod : ∀ g : Fin m, Real.exp (-(2 * Real.log k)) ≤
      ∏ v ∈ F.image (fun w => Rec.snoc w h g), pbit k A v := by
    intro g
    rw [prod_pbit]
    apply Real.exp_le_exp.2
    have hinj : Set.InjOn (fun w : Rec k m => Rec.snoc w h g) (F : Set (Rec k m)) := by
      intro w hw w' hw' he
      exact (Rec.snoc_injective_of_ht_le (hF w hw).2 (hF w' hw').2 hh he).1
    have hsum : ∑ v ∈ F.image (fun w => Rec.snoc w h g), lam A (Rec.gap v) =
        ∑ w ∈ F, lam A (h + 1 - Rec.ht w) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [Rec.gap_snoc (hF w hw).2 hh (hF w hw).1]
    have hle : ∑ w ∈ F, lam A (h + 1 - Rec.ht w) ≤ 2 :=
      (sum_le_sum_Icc_of_count (lam A) (lam_antitone A) (fun w : Rec k m => h + 1 - Rec.ht w)
        F.card F rfl hc).trans (sum_lam_le_two A F.card)
    rw [hsum]
    nlinarith
  have hx0 : 0 < Real.exp (-(2 * Real.log k)) := Real.exp_pos _
  have hle1 : ∀ g : Fin m, ∏ v ∈ F.image (fun w => Rec.snoc w h g), pbit k A v ≤ 1 := fun g =>
    Finset.prod_le_one (fun v _ => (pbit_pos k A v).le) (fun v _ => pbit_le_one k A v)
  calc ∏ g : Fin m, (1 - ∏ v ∈ F.image (fun w => Rec.snoc w h g), pbit k A v)
      ≤ ∏ _g : Fin m, (1 - Real.exp (-(2 * Real.log k))) :=
        Finset.prod_le_prod (fun g _ => by linarith [hle1 g]) (fun g _ => by linarith [hprod g])
    _ = (1 - Real.exp (-(2 * Real.log k))) ^ m := by simp
    _ ≤ (Real.exp (-(Real.exp (-(2 * Real.log k))))) ^ m :=
        pow_le_pow_left₀ (by linarith [hle1, (Real.exp_le_one_iff.2
          (by linarith : -(2 * Real.log (k : ℝ)) ≤ 0))]) (Real.one_sub_le_exp_neg _) m
    _ = Real.exp (-((m : ℝ) / (k : ℝ) ^ 2)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        have : Real.exp (-(2 * Real.log (k : ℝ))) = 1 / (k : ℝ) ^ 2 := by
          rw [Real.exp_neg, show (2 : ℝ) * Real.log k = ((2 : ℕ) : ℝ) * Real.log k by norm_num,
            Real.exp_nat_mul, Real.exp_log hkpos, one_div]
        rw [this]
        ring

/-! ### The union bound -/

/-- **Lemma 4.1** (quantitative form): the probability that the random tree violates the
extension hypothesis is at most `k · (|𝒲| + 1)^k · exp(-m / k²)`. -/
theorem prob_not_extHyp_le {k m A : ℕ} (hk : 1 ≤ k) (hA : 1 ≤ A) :
    prob (pbit k A) {ξ : Rec k m → Bool | ¬ ExtHyp (treeOf ξ)} ≤
      (k : ℝ) * (((m + 1) ^ k + 1 : ℕ) : ℝ) ^ k * Real.exp (-((m : ℝ) / (k : ℝ) ^ 2)) := by
  classical
  have _ := hA
  let Cond : ℕ × Finset (Rec k m) → Prop := fun p =>
    p.1 < k ∧ (∀ w ∈ p.2, w ≠ Rec.emp ∧ Rec.ht w ≤ p.1) ∧
      ∀ t : ℕ, (p.2.filter fun w => p.1 + 1 - Rec.ht w ≤ t).card ≤ t
  let Ev : ℕ × Finset (Rec k m) → Set (Rec k m → Bool) := fun p =>
    {ξ | Cond p ∧ ∀ g : Fin m, ∃ w ∈ p.2, ξ (Rec.snoc w p.1 g) = false}
  let S : Finset (ℕ × Finset (Rec k m)) :=
    range k ×ˢ (univ.filter fun F : Finset (Rec k m) => F.card ≤ k)
  have hsub : {ξ : Rec k m → Bool | ¬ ExtHyp (treeOf ξ)} ⊆ ⋃ p ∈ S, Ev p := by
    intro ξ hξ
    change ¬ ExtHyp (treeOf ξ) at hξ
    unfold ExtHyp at hξ
    push Not at hξ
    obtain ⟨h, hh, F, hFT, hF, hc, hg⟩ := hξ
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨(h, F), ?_, ⟨hh, hF, hc⟩, ?_⟩
    · have hcard : F.card ≤ k := by
        have := hc (h + 1)
        rw [filter_true_of_mem (fun w _ => Nat.sub_le _ _)] at this
        omega
      simp [S, hh, hcard]
    · intro g
      obtain ⟨w, hw, hnot⟩ := hg g
      refine ⟨w, hw, ?_⟩
      rw [snoc_mem_treeOf_iff (hFT hw) (hF w hw).1 (hF w hw).2 hh] at hnot
      simpa using hnot
  have hEv : ∀ p ∈ S, prob (pbit k A) (Ev p) ≤ Real.exp (-((m : ℝ) / (k : ℝ) ^ 2)) := by
    intro p _
    by_cases hC : Cond p
    · have : Ev p = {ξ | ∀ g : Fin m, ∃ w ∈ p.2, ξ (Rec.snoc w p.1 g) = false} := by
        ext ξ
        simp [Ev, hC]
      rw [this]
      exact prob_event_le hk hC.1 p.2 hC.2.1 hC.2.2
    · have : Ev p = ∅ := by
        ext ξ
        simp [Ev, hC]
      rw [this, prob_empty']
      positivity
  have hScard : S.card ≤ k * ((m + 1) ^ k + 1) ^ k := by
    have h1 := card_filter_card_le (α := Rec k m) k
    have h2 : Fintype.card (Rec k m) = (m + 1) ^ k := by
      simp
    rw [h2] at h1
    simp only [S, card_product, card_range]
    exact Nat.mul_le_mul_left _ h1
  calc prob (pbit k A) {ξ : Rec k m → Bool | ¬ ExtHyp (treeOf ξ)}
      ≤ prob (pbit k A) (⋃ p ∈ S, Ev p) := prob_mono (pbit_mem k A) hsub
    _ ≤ ∑ p ∈ S, prob (pbit k A) (Ev p) := prob_iUnion_le (pbit_mem k A) S Ev
    _ ≤ ∑ _p ∈ S, Real.exp (-((m : ℝ) / (k : ℝ) ^ 2)) := Finset.sum_le_sum hEv
    _ = (S.card : ℝ) * Real.exp (-((m : ℝ) / (k : ℝ) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) * (((m + 1) ^ k + 1 : ℕ) : ℝ) ^ k * Real.exp (-((m : ℝ) / (k : ℝ) ^ 2)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact_mod_cast hScard

/-! ### The numeric corollary -/

theorem log_le_div_eight_add_two {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 8 + 2 := by
  have h1 : Real.log (x / 8) ≤ x / 8 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hx.ne' (by norm_num)] at h1
  have h2 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h3 : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  linarith

/-- **Lemma 4.1** with the paper's choice `m = k⁵`: the failure probability is at most `1/4`
once `k` is large. -/
theorem prob_not_extHyp_le_quarter {k A : ℕ} (hk : 1000 ≤ k) (hA : 1 ≤ A) :
    prob (pbit k A) {ξ : Rec k (k ^ 5) → Bool | ¬ ExtHyp (treeOf ξ)} ≤ 1 / 4 := by
  refine (prob_not_extHyp_le (by omega) hA).trans ?_
  have hk' : (1000 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  -- the natural-number bound `(k^5+1)^k + 1 ≤ k^(6k)`
  have hnat : (k ^ 5 + 1) ^ k + 1 ≤ k ^ (6 * k) := by
    have h1 : 2 * (k ^ 5 + 1) ≤ k ^ 6 := by
      have : 3 * k ^ 5 ≤ k ^ 6 := by
        rw [pow_succ k 5, mul_comm]
        exact Nat.mul_le_mul_left _ (by omega)
      have : k ≤ k ^ 5 := Nat.le_self_pow (by norm_num) k
      omega
    have h2 : 1 ≤ (k ^ 5 + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    have h3 : (2 : ℕ) ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (k ^ 5 + 1) ^ k + 1 ≤ 2 * (k ^ 5 + 1) ^ k := by omega
      _ ≤ 2 ^ k * (k ^ 5 + 1) ^ k := Nat.mul_le_mul_right _ h3
      _ = (2 * (k ^ 5 + 1)) ^ k := (mul_pow _ _ _).symm
      _ ≤ (k ^ 6) ^ k := Nat.pow_le_pow_left h1 k
      _ = k ^ (6 * k) := by rw [← pow_mul]
  have hreal : (((k ^ 5 + 1) ^ k + 1 : ℕ) : ℝ) ^ k ≤ (k : ℝ) ^ (6 * k * k) := by
    calc (((k ^ 5 + 1) ^ k + 1 : ℕ) : ℝ) ^ k ≤ (((k ^ (6 * k) : ℕ)) : ℝ) ^ k :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnat) k
      _ = (k : ℝ) ^ (6 * k * k) := by push_cast; rw [← pow_mul]
  have hexp : Real.exp (-(((k ^ 5 : ℕ) : ℝ) / (k : ℝ) ^ 2)) = Real.exp (-((k : ℝ) ^ 3)) := by
    congr 2
    push_cast
    field_simp
  rw [hexp]
  have hlog := log_le_div_eight_add_two hkpos
  have hlog0 : 0 ≤ Real.log (k : ℝ) := Real.log_natCast_nonneg k
  have hpow : (k : ℝ) * (k : ℝ) ^ (6 * k * k) =
      Real.exp (((6 * k * k + 1 : ℕ) : ℝ) * Real.log k) := by
    rw [Real.exp_nat_mul, Real.exp_log hkpos, pow_succ, mul_comm]
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    have h2 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have h3 : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  calc (k : ℝ) * (((k ^ 5 + 1) ^ k + 1 : ℕ) : ℝ) ^ k * Real.exp (-((k : ℝ) ^ 3))
      ≤ (k : ℝ) * (k : ℝ) ^ (6 * k * k) * Real.exp (-((k : ℝ) ^ 3)) := by
        gcongr
    _ = Real.exp (((6 * k * k + 1 : ℕ) : ℝ) * Real.log k - (k : ℝ) ^ 3) := by
        rw [hpow, ← Real.exp_add]
        congr 1
    _ ≤ Real.exp (-Real.log 4) := by
        apply Real.exp_le_exp.2
        push_cast
        have hk2 : (1000000 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        have h1 : (6 * (k : ℝ) * k + 1) * Real.log k ≤ (6 * (k : ℝ) * k + 1) * (k / 8 + 2) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        nlinarith
    _ = 1 / 4 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]
        norm_num

end NQT
