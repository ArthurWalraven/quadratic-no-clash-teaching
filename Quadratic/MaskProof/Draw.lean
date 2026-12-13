import Quadratic.MaskProof.Powers

/-!
# A simultaneous realization of the five good events
-/

open Finset ShortRecords.Table
open scoped Classical

noncomputable section

namespace Quadratic.MaskProof

variable {n q k m L M : ℕ} {K : Type} [Field K] [Fintype K]

theorem Scale.sparse_decay (h : Scale n q k m L M (Fintype.card K)) [NeZero q] :
    pr (SparseFail (q := q) (k := k) (m := m) (K := K) 1000 M (1000000*M)) ≤
      1 / (k : ℝ) := by
  refine (sparse_pr (z := 1 / (k : ℝ)^30) h.window (h.inv_small.trans (by norm_num)) (by positivity)
    (by simpa only [Nat.cast_ofNat] using h.step_decay)).trans ?_
  have h₁ := pow_le_pow_left₀ (by positivity) h.entry_size M
  have h₂ := pow_le_pow_left₀ (by positivity) (h.map_size (K := K) rfl) (M*1000)
  have h₃ := pow_le_pow_left₀ (by positivity) (h.pow_add_one h.slot_size) (1000000*M)
  rw [← mul_assoc, ← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃
      (by positivity) (by positivity)) (by positivity)) ?_
  rw [div_pow, one_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    ← pow_add, ← pow_add, mul_one_div, div_le_div_iff₀ (pow_pos h.kpos _) h.kpos, one_mul,
    ← pow_succ]
  have hm := h.range
  exact pow_le_pow_right₀ h.kone (by omega)

def failure (M : ℕ) (w : Draw q k m K) : Prop :=
  ¬Function.Injective w.1 ∨ SparseFail 1000 M (1000000*M) w ∨
    miss w.2 ∨ wideBlock 1000 w.2 ∨ ThinUnion M w.2

/-- In addition to the integer density bound used downstream, all nonempty
unions of up to M entries in distinct blocks attain the half-rate threshold. -/
theorem Scale.draw (h : Scale n q k m L M (Fintype.card K)) :
    ∃ D : Masks q k m K, D.Good L M 1000 1000000 ∧
      ∀ T : Finset (Fin q), 1 ≤ #T → #T ≤ M → ∀ g : Fin q → Fin m,
        Fintype.card K * (#T * (Real.log k / q)) / 2 ≤
          (↑(#(univ.filter fun y => D.blocked T g y)) : ℝ) := by
  let : NeZero q := ⟨(by exact_mod_cast h.qpos : 0 < q).ne'⟩
  let : NeZero k := ⟨(by exact_mod_cast h.kpos : 0 < k).ne'⟩
  have h₁ : pr (fun w : Draw q k m K => ¬Function.Injective w.1) ≤ 1 / (k : ℝ) := by
    rw [pr_fst (fun a : Slot q k m → K => ¬Function.Injective a)]
    exact (collision_pr _ _).trans h.collision_decay
  have h₂ := h.sparse_decay
  have h₃ : pr (fun w : Draw q k m K => miss w.2) ≤ 1 / (k : ℝ) := by
    rw [pr_snd miss]
    exact (miss_pr h.rate_eq).trans h.miss_decay
  have h₄ : pr (fun w : Draw q k m K => wideBlock 1000 w.2) ≤ 1 / (k : ℝ) := by
    rw [pr_snd (wideBlock 1000)]
    exact wide_pr.trans h.wide_decay
  have h₅ : pr (fun w : Draw q k m K => ThinUnion M w.2) ≤ 1 / (k : ℝ) := by
    rw [pr_snd (ThinUnion M)]
    exact (thin_union_pr h.rate_lo (h.rate_hi.trans h.inv_small)
      (h.window.trans h.inv_small)).trans h.density_decay
  have hs : pr (failure (q := q) (k := k) (m := m) (K := K) M) < 1 := by
    unfold failure
    refine lt_of_le_of_lt ((pr_or _ _).trans (add_le_add h₁
      ((pr_or _ _).trans (add_le_add h₂ ((pr_or _ _).trans (add_le_add h₃
        ((pr_or _ _).trans (add_le_add h₄ h₅)))))))) ?_
    have hl := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1000000) h.klarge
    linarith
  obtain ⟨w,hw⟩ := pr_good hs
  simp only [failure,not_or,not_not] at hw
  obtain ⟨ha,hb,hc,hd,he⟩ := hw
  refine ⟨make w ha,⟨quota ha hc,?_,rectangle ha hd,sparse ha hb⟩,?_⟩
  · intro T ht g
    have hr : 1 ≤ #T ∧ #T ≤ M := by have := h.range; omega
    exact density ha h.rate_eq he T hr.1 hr.2 g
  intro T ht hm g
  have hc : Covered T g w.2 := by
    by_contra hn
    exact he ⟨T,mem_univ _,g,mem_univ _,ht,hm,hn⟩
  simpa only [Covered,h.rate_eq,blocked_iff] using hc

end Quadratic.MaskProof

end
