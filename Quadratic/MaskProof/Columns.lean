import Quadratic.MaskProof.Sparse
import ShortRecords.Table.Trials

/-!
# Common versions and exclusion of monochromatic rectangles
-/

open Finset Real ShortRecords.Table
open scoped Classical

noncomputable section

namespace Quadratic.MaskProof

variable {q k m B : ℕ} {K : Type}

abbrev Column (q m : ℕ) (K : Type) := Fin m → K → Fin q

def column (w : Grid q m K) (b : Fin q) : Column q m K := fun g x => w x b g

def noVersion (v : Column q m K) : Prop :=
  ∃ S : Finset K, #S ≤ 3*q ∧ ∀ g, ¬∀ x ∈ S, vote q (v g x)

def wide (B : ℕ) (v : Column q m K) : Prop :=
  Rectangle B (fun g x => ¬vote q (v g x))

def miss (w : Grid q m K) := ∃ b ∈ univ, noVersion (column w b)

def wideBlock (B : ℕ) (w : Grid q m K) := ∃ b ∈ univ, wide B (column w b)

theorem quota {w : Draw q k m K} (ha : Function.Injective w.1) (hm : ¬miss w.2)
    (b : Fin q) (S : Finset K) (hs : #S ≤ 3*q) :
    ∃ g : Fin m, ∀ x ∈ S, ¬(make w ha).hit b g x := by
  obtain ⟨g,hg⟩ : ∃ g, ∀ x ∈ S, vote q (column w.2 b g x) := by
    by_contra h
    exact hm ⟨b,mem_univ _,S,hs,fun g hg => h ⟨g,hg⟩⟩
  exact ⟨g,fun x hx h => h (hg x hx)⟩

theorem rectangle {w : Draw q k m K} (ha : Function.Injective w.1)
    (hw : ¬wideBlock B w.2) (b : Fin q) :
    ¬Rectangle B ((make w ha).hit b) := fun h => hw ⟨b,mem_univ _,h⟩

variable [Fintype K] [NeZero q]

theorem column_pr (P : Column q m K → Prop) {p : ℝ} (h : pr P ≤ p) :
    pr (fun w : Grid q m K => ∃ b ∈ univ, P (column w b)) ≤ q * p := by
  let e : (Fin q → Column q m K) ≃ Grid q m K :=
    ⟨fun a x b g => a b g x, column, fun _ => rfl, fun _ => rfl⟩
  rw [← pr_equiv e]
  have hb (b : Fin q) (_ : b ∈ (univ : Finset (Fin q))) :
      pr (fun a : Fin q → Column q m K => P (a b)) ≤ p := (pr_at b P).trans_le h
  change pr (fun x : Fin q → Column q m K => ∃ i ∈ univ, P (x i)) ≤ _
  simpa only [card_univ, Fintype.card_fin] using
    pr_exists_le univ (fun b (a : Fin q → Column q m K) => P (a b)) hb

theorem miss_pr [NeZero k] (he : rate q q = log k / q) :
    pr (miss (q := q) (m := m) (K := K)) ≤
      q * (((Fintype.card K : ℝ) + 1)^(3*q) * exp (-(m * (1 / (k : ℝ)^3)))) := by
  refine column_pr noVersion ?_
  unfold noVersion
  refine pr_sets (3*q) (fun S (v : Column q m K) => ∀ g, ¬∀ x ∈ S, vote q (v g x))
    (by positivity) ?_
  intro S hs
  refine all_miss _ (fun u : K → Fin q => ∀ x ∈ S, vote q (u x)) ?_
  rw [pr_all S (fun _ => vote (q := q) q), prod_const]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le (vote_ge q q) #S)
  rw [← exp_nat_mul]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hk : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  calc
    _ = exp ((3*q : ℕ) * -(rate q q)) := by
      rw [he, Nat.cast_mul, show (↑(3:ℕ) : ℝ) * q * -(log k / q) =
          -((↑(3:ℕ) : ℝ) * log k) by field_simp, exp_neg, exp_nat_mul, exp_log hk, one_div]
    _ ≤ _ := exp_le_exp.mpr (mul_le_mul_of_nonpos_right
      (by exact_mod_cast hs) (neg_nonpos.mpr (rate_nonneg q q)))

theorem wide_pr :
    pr (wideBlock (q := q) (m := m) (K := K) B) ≤
      q * ((Fintype.card K : ℝ) * m * rate q q ^ B)^B := by
  refine column_pr (wide B) ?_
  refine rectangle_pr _ (fun v : K → Fin q => fun x => ¬vote q (v x)) B
    (pow_nonneg (rate_nonneg _ _) _) ?_
  intro U hu
  rw [pr_all U (fun _ (v : Fin q) => ¬vote q v), prod_const, hu]
  exact pow_le_pow_left₀ (pr_nonneg _) ((missing_le _ _).trans (fraction_le _ _)) _

end Quadratic.MaskProof

end
