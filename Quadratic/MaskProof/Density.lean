import Quadratic.MaskProof.Columns

/-!
# Coverage by a union of versions in distinct blocks

The discrete draw rounds the probability down. We account for this loss
before applying the lower-tail inequality to the independent color rows.
-/

open Finset Real ShortRecords.Table
open scoped Classical

noncomputable section

namespace Quadratic.MaskProof

variable {q k m B L M : ℕ} {K : Type}

theorem accurate_exp {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1 / 64) :
    exp (-x) ≤ 1 - 63*x/64 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos x)]
  nlinarith [mul_nonneg (sub_nonneg.mpr (show 63*x / 64 ≤ 1 by linarith))
    (sub_nonneg.mpr (add_one_le_exp x)), mul_nonneg hx (sub_nonneg.mpr h1)]

variable [NeZero q]

theorem accurate_vote (hlo : 64 / (q : ℝ) ≤ rate q q) (hhi : rate q q ≤ 1/64) :
    pr (vote (q := q) q) ≤ exp (-(31 * rate q q / 32)) := by
  have hp := rate_nonneg q q
  have hr : 63 * rate q q / 64 ≤ fraction q q := by
    unfold fraction
    linarith [accurate_exp hp hhi]
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hfl : fraction q q ≤ pr (fun x : Fin q => ¬vote q x) + 1 / q := by
    rw [missing_pr, ← add_div, le_div_iff₀ hq, mul_comm]
    exact (Nat.lt_floor_add_one _).le
  rw [pr_not] at hfl
  have h := div_le_div_of_nonneg_right hlo (by norm_num : (0 : ℝ) ≤ 64)
  rw [div_right_comm] at h
  linarith [add_one_le_exp (-(31 * rate q q / 32))]

theorem covered_pr (T : Finset (Fin q)) (g : Fin q → Fin m)
    (hlo : 64 / (q : ℝ) ≤ rate q q) (hhi : rate q q ≤ 1/64)
    (hs : #T * rate q q ≤ 1/64) :
    15 * (#T * rate q q) / 16 ≤ pr (forbidden (versions T g)) := by
  have he : pr (fun w : Row q m => ¬forbidden (versions T g) w) =
      pr (vote (q := q) q) ^ #T := by
    have hh := pr_all T (fun i (v : Fin m → Fin q) => vote q (v (g i)))
    simp only [pr_at _ (vote (q := q) q), prod_const] at hh
    refine (pr_congr ?_).trans hh
    intro w
    simp [forbidden,versions]
  have hp := pow_le_pow_left₀ (pr_nonneg _) (accurate_vote hlo hhi) #T
  rw [← exp_nat_mul, mul_neg] at hp
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) #T) (rate_nonneg q q)
  have he' := hp.trans (accurate_exp (by linarith) (by linarith))
  rw [pr_not] at he
  linarith

variable [Fintype K]

theorem lower_tail {X : Type} [Fintype X] [Nonempty X]
    (P : X → Prop) [DecidablePred P] (p : ℝ) (hp : 15*p/16 ≤ pr P) :
    pr (fun w : K → X =>
      (↑(#(univ.filter fun i => P (w i))) : ℝ) < Fintype.card K * p / 2) ≤
        exp (-(Fintype.card K * p / 16)) := by
  let e := Fintype.equivFin K
  let d : (Fin (Fintype.card K) → X) ≃ (K → X) :=
    ⟨fun a i => a (e i),fun a i => a (e.symm i),fun a => by ext; simp, fun a => by ext; simp⟩
  rw [← pr_equiv d]
  refine le_trans (pr_le ?_) (pr_too_few P (Fintype.card K) p hp)
  intro w hw
  have he : #(univ.filter fun i => P (d w i)) = #(univ.filter fun i => P (w i)) := by
    refine card_bij' (fun i _ => e i) (fun i _ => e.symm i) ?_ ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro i hi
      simpa [d] using hi
    · exact fun _ _ => e.symm_apply_apply _
    · exact fun _ _ => e.apply_symm_apply _
  rwa [he] at hw

def Covered (T : Finset (Fin q)) (g : Fin q → Fin m) (w : Grid q m K) :=
  Fintype.card K * (#T * rate q q) / 2 ≤
    (↑(#(univ.filter fun y => forbidden (versions T g) (w y))) : ℝ)

def ThinUnion (M : ℕ) (w : Grid q m K) :=
  ∃ T ∈ (univ : Finset (Finset (Fin q))), ∃ g ∈ (univ : Finset (Fin q → Fin m)),
    1 ≤ #T ∧ #T ≤ M ∧ ¬Covered T g w

theorem thin_union_pr (hlo : 64 / (q : ℝ) ≤ rate q q) (hhi : rate q q ≤ 1/64)
    (hb : M * rate q q ≤ 1/64) :
    pr (ThinUnion (q := q) (m := m) (K := K) M) ≤
      (2 : ℝ)^q * ((m : ℝ)^q * exp (-(Fintype.card K * rate q q / 16))) := by
  have h (T : Finset (Fin q)) (g : Fin q → Fin m) :
      pr (fun w : Grid q m K => 1 ≤ #T ∧ #T ≤ M ∧ ¬Covered T g w) ≤
        exp (-(Fintype.card K * rate q q / 16)) := by
    by_cases hT : 1 ≤ #T ∧ #T ≤ M
    · have hsmall := (mul_le_mul_of_nonneg_right (by exact_mod_cast hT.2 : (#T : ℝ) ≤ M)
        (rate_nonneg q q)).trans hb
      refine le_trans (pr_le ?_) ((lower_tail (K := K) _ _
        (covered_pr T g hlo hhi hsmall)).trans ?_)
      · exact fun w hw => lt_of_not_ge hw.2.2
      rw [exp_le_exp,neg_le_neg_iff]
      have ht : (1 : ℝ) ≤ #T := by exact_mod_cast hT.1
      gcongr
      exact le_mul_of_one_le_left (rate_nonneg _ _) ht
    rw [pr_card, filter_false_of_mem (by rintro w _ ⟨h₁,h₂,_⟩; exact hT ⟨h₁,h₂⟩)]
    simp [le_of_lt (exp_pos _)]
  have he (T : Finset (Fin q)) (_ : T ∈ univ) :=
    pr_exists_le univ (fun g (w : Grid q m K) => 1 ≤ #T ∧ #T ≤ M ∧ ¬Covered T g w)
      (fun g _ => h T g)
  unfold ThinUnion
  simpa only [card_univ,Fintype.card_finset,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using
    pr_exists_le univ (fun T (w : Grid q m K) => ∃ g ∈ univ,
      1 ≤ #T ∧ #T ≤ M ∧ ¬Covered T g w) he

end Quadratic.MaskProof

end
