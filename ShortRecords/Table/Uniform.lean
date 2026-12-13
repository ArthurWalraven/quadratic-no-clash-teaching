import ShortRecords.Interface

/-!
# Uniform sampling from finite tables
-/

open Finset
open scoped Classical

noncomputable section

namespace ShortRecords.Table

variable {X Y I : Type} [Fintype X] [Fintype Y]

def avg (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

def pr (P : X → Prop) : ℝ := avg fun x => if P x then 1 else 0

lemma avg_le {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

lemma avg_congr {f g : X → ℝ} (h : ∀ x, f x = g x) : avg f = avg g :=
  congrArg avg (funext h)

lemma avg_const [Nonempty X] (a : ℝ) : avg (fun _ : X => a) = a := by
  have hc : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp [avg, mul_div_cancel_left₀ _ hc]

lemma avg_add (f g : X → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg, sum_add_distrib, add_div]

lemma avg_sub (f g : X → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  simp [avg, sum_sub_distrib, sub_div]

lemma avg_mul (a : ℝ) (f : X → ℝ) : avg (fun x => a * f x) = a * avg f := by
  simp [avg, ← mul_sum, mul_div_assoc]

lemma avg_mul' (f : X → ℝ) (a : ℝ) : avg (fun x => f x * a) = avg f * a := by
  simp [avg, ← sum_mul, div_mul_eq_mul_div]

lemma avg_comm (f : X → Y → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg fun x => f x y) := by
  unfold avg
  rw [← sum_div, ← sum_div, sum_comm, div_right_comm]

lemma avg_pair (f : X × Y → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x,y))) := by
  unfold avg
  rw [Fintype.sum_prod_type, ← sum_div, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma avg_equiv (e : X ≃ Y) (f : Y → ℝ) : avg (fun x => f (e x)) = avg f := by
  rw [avg, avg, e.sum_comp, Fintype.card_congr e]

lemma sq_avg_le [Nonempty X] (f : X → ℝ) : avg f ^ 2 ≤ avg (fun x => f x ^ 2) := by
  have h : avg (fun x => 2 * avg f * f x - avg f ^ 2) ≤ avg (fun x => f x ^ 2) := by
    apply avg_le
    intro x
    nlinarith [sq_nonneg (f x - avg f)]
  rw [avg_sub, avg_mul, avg_const] at h
  linarith

lemma pr_congr {P Q : X → Prop} (h : ∀ x, P x ↔ Q x) : pr P = pr Q :=
  congrArg pr (funext fun x => propext (h x))

lemma pr_le {P Q : X → Prop} (h : ∀ x, P x → Q x) : pr P ≤ pr Q := by
  apply avg_le
  intro x
  by_cases hx : P x
  · simp [hx, h x hx]
  · simp [hx]
    split <;> norm_num

lemma pr_card (P : X → Prop) [DecidablePred P] :
    pr P = (↑(#(univ.filter P)) : ℝ) / Fintype.card X := by
  unfold pr avg
  congr 1
  rw [← sum_boole P]
  exact sum_congr rfl fun x _ => by by_cases h : P x <;> simp [h]

lemma pr_nonneg (P : X → Prop) : 0 ≤ pr P := by
  rw [pr_card]
  positivity

lemma pr_one [Nonempty X] {P : X → Prop} (h : ∀ x, P x) : pr P = 1 := by
  simp [pr, h, avg_const]

lemma pr_not [Nonempty X] (P : X → Prop) : pr (fun x => ¬P x) = 1 - pr P := by
  unfold pr
  rw [← avg_const (X := X) 1, ← avg_sub]
  exact avg_congr fun x => by by_cases h : P x <;> simp [h, avg_const]

lemma pr_le_one [Nonempty X] (P : X → Prop) : pr P ≤ 1 :=
  sub_nonneg.mp ((pr_not P) ▸ pr_nonneg (fun x => ¬P x) : 0 ≤ 1 - pr P)

lemma pr_or (P Q : X → Prop) : pr (fun x => P x ∨ Q x) ≤ pr P + pr Q := by
  unfold pr
  rw [← avg_add]
  apply avg_le
  intro x
  by_cases h : P x <;> by_cases k : Q x <;> simp [h, k]

lemma pr_exists (U : Finset I) (P : I → X → Prop) :
    pr (fun x => ∃ i ∈ U, P i x) ≤ ∑ i ∈ U, pr (P i) := by
  induction U using Finset.induction_on with
  | empty => simp [pr, avg]
  | @insert i U hi ih =>
    simp only [exists_mem_insert, sum_insert hi]
    exact (pr_or _ _).trans (add_le_add_right ih _)

lemma pr_exists_le (U : Finset I) (P : I → X → Prop) {p : ℝ}
    (h : ∀ i ∈ U, pr (P i) ≤ p) :
    pr (fun x => ∃ i ∈ U, P i x) ≤ U.card * p := by
  refine (pr_exists U P).trans ?_
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h

lemma pr_good [Nonempty X] {P : X → Prop} (h : pr P < 1) : ∃ x, ¬P x := by
  by_contra! h'
  exact ne_of_lt h (pr_one h')

lemma pr_equiv (e : X ≃ Y) (P : Y → Prop) : pr (fun x => P (e x)) = pr P :=
  avg_equiv e (fun y => if P y then 1 else 0)

lemma pr_pair (P : X × Y → Prop) : pr P = avg (fun x => pr fun y => P (x,y)) :=
  avg_pair (fun p => if P p then 1 else 0)

lemma pr_and (P : X → Prop) (Q : Y → Prop) :
    pr (fun w : X × Y => P w.1 ∧ Q w.2) = pr P * pr Q := by
  rw [pr_pair]
  unfold pr
  rw [← avg_mul']
  apply avg_congr
  intro x
  by_cases h : P x <;> simp [h, avg]

lemma pr_fst [Nonempty Y] (P : X → Prop) :
    pr (fun w : X × Y => P w.1) = pr P := by
  simpa [pr_one (X := Y) (P := fun _ => True) fun _ => trivial] using
    pr_and P (fun _ : Y => True)

lemma pr_snd [Nonempty X] (P : Y → Prop) :
    pr (fun w : X × Y => P w.2) = pr P := by
  rw [pr_pair]
  exact avg_const (X := X) (pr P)

variable [Fintype I] [DecidableEq I]

lemma avg_prod (f : I → X → ℝ) :
    avg (fun a : I → X => ∏ i, f i (a i)) = ∏ i, avg (f i) := by
  unfold avg
  rw [prod_div_distrib, Fintype.prod_sum, prod_const, card_univ, Fintype.card_fun,
    Nat.cast_pow]

lemma avg_prod_on [Nonempty X] (U : Finset I) (f : I → X → ℝ) :
    avg (fun a : I → X => ∏ i ∈ U, f i (a i)) = ∏ i ∈ U, avg (f i) := by
  have h := avg_prod (fun i x => if i ∈ U then f i x else 1)
  simp only [Fintype.prod_ite_mem] at h
  rw [h, ← Fintype.prod_ite_mem U]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ U <;> simp [hi, avg_const]

lemma pr_all [Nonempty X] (U : Finset I) (P : I → X → Prop) :
    pr (fun a : I → X => ∀ i ∈ U, P i (a i)) = ∏ i ∈ U, pr (P i) := by
  unfold pr
  convert avg_prod_on U (fun i x => if P i x then 1 else 0) using 1
  exact avg_congr fun a => by
    rw [prod_boole]
    by_cases h : ∀ i ∈ U, P i (a i) <;> simp [h]

lemma pr_at [Nonempty X] (i : I) (P : X → Prop) :
    pr (fun a : I → X => P (a i)) = pr P := by
  simpa using pr_all {i} (fun _ => P)

lemma pr_redraw (j : I) (P : (I → X) → Prop) [Nonempty X] :
    pr P = avg (fun a : I → X => pr fun x => P (Function.update a j x)) := by
  let swap : (I → X) × X → (I → X) × X :=
    fun p => (Function.update p.1 j p.2, p.1 j)
  have hs : Function.Involutive swap := fun p => by simp [swap]
  let e : (I → X) × X ≃ (I → X) × X := ⟨swap, swap, hs, hs⟩
  rw [← pr_fst (Y := X) P, ← pr_equiv e, pr_pair]
  rfl

end ShortRecords.Table
