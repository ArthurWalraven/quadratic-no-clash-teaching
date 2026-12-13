import UnlabeledCompression.Bounds
import Mathlib.Tactic.FinCases

/-!
# Projections of interspersed triples and marked positions

A pattern has one `false` per old location and one `true` per triple. The pattern is
used only in the existence proof. It is not part of the unlabeled message.
-/

open Finset
open scoped Classical

namespace UnlabeledCompression

def Alternates : Bool → List Bool → Prop
  | _, [] => True
  | b, x :: xs => x = b ∧ Alternates (!b) xs

abbrev Pick := Fin 3

def choices : ℕ → Finset (List Pick)
  | 0 => {[]}
  | t + 1 => ((univ : Finset Pick) ×ˢ choices t).image (fun p => p.1 :: p.2)

theorem card_choices (t : ℕ) : (choices t).card = 3 ^ t := by
  induction t with
  | zero => simp [choices]
  | succ t ih =>
    rw [choices, card_image_of_injective, card_product, ih, pow_succ']
    · simp [Pick]
    · rintro ⟨i, c⟩ ⟨j, d⟩ h
      simpa using h

@[simp] theorem mem_choices {t : ℕ} {c : List Pick} :
    c ∈ choices t ↔ c.length = t := by
  induction t generalizing c with
  | zero => simp [choices]
  | succ t ih => cases c <;> simp [choices, ih]

variable {A : Type*}

def pair (i : Pick) (x y z : A) : A × A :=
  if i = 0 then (x, y) else if i = 1 then (x, z) else (y, z)

def project : List Bool → List Pick → List A → List A
  | false :: p, c, x :: xs => x :: project p c xs
  | true :: p, i :: c, x :: y :: z :: xs =>
    (pair i x y z).1 :: (pair i x y z).2 :: project p c xs
  | _, _, _ => []

/-- A witness for `t` triples and all the marks `us` in a list `xs`, with pattern `p`.
The labels `h` alternate inside every triple. -/
inductive Blocks (h : A → Bool) : ℕ → List Bool → List A → List A → Prop where
  | nil : Blocks h 0 [] [] []
  | mark {t p xs us} (x : A) : Blocks h t p xs us →
      Blocks h t (false :: p) (x :: xs) (x :: us)
  | triple {t p xs us} (x y z : A) (hy : h y = !(h x)) (hz : h z = h x) :
      Blocks h t p xs us → Blocks h (t + 1) (true :: p) (x :: y :: z :: xs) us

namespace Blocks

variable {h : A → Bool} {t : ℕ} {p : List Bool} {xs us : List A}

theorem lengths (B : Blocks h t p xs us) :
    xs.length = 3 * t + us.length ∧ p.length = t + us.length := by
  induction B <;> simp <;> omega

theorem project_length (B : Blocks h t p xs us) {c : List Pick} (hc : c ∈ choices t) :
    (project p c xs).length = 2 * t + us.length := by
  induction B generalizing c with
  | nil => simp [project]
  | mark _ _ ih => simp only [project, List.length_cons, ih hc, Nat.add_assoc]
  | triple x y z _ _ _ ih =>
    cases c with
    | nil => simp at hc
    | cons i c =>
      simp only [mem_choices, List.length_cons, Nat.succ.injEq] at hc
      simp only [project, List.length_cons, ih (mem_choices.mpr hc)]
      omega

theorem project_sublist (B : Blocks h t p xs us) (c : List Pick) :
    (project p c xs).Sublist xs := by
  induction B generalizing c with
  | nil => simp [project]
  | mark x _ ih => exact (ih c).cons_cons x
  | triple x y z _ _ _ ih =>
    cases c with
    | nil => simp [project]
    | cons i c =>
      fin_cases i
      · exact (((ih c).cons z).cons_cons y).cons_cons x
      · exact (((ih c).cons_cons z).cons y).cons_cons x
      · exact (((ih c).cons_cons z).cons_cons y).cons x

theorem project_map (B : Blocks h t p xs us) (c : List Pick) (g : A → Bool) :
    project p c (xs.map g) = (project p c xs).map g := by
  induction B generalizing c with
  | nil => simp [project]
  | mark _ _ ih => simp [project, ih]
  | triple x y z _ _ _ ih =>
    cases c with
    | nil => simp [project]
    | cons i c =>
      simp only [project, List.map_cons, ih, pair]
      split_ifs <;> rfl

/-- All choices keep a marked location at the same index in the shortened list. -/
theorem fixed_index (B : Blocks h t p xs us) {a : A} (ha : a ∈ us) :
    ∃ i < xs.length, ∀ c ∈ choices t, (project p c xs)[i]? = some a := by
  induction B with
  | nil => simp at ha
  | mark x _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨0, by simp, fun _ _ => rfl⟩
    obtain ⟨i, hi, he⟩ := ih ha
    refine ⟨i + 1, by simpa, fun c hc => ?_⟩
    simpa only [project, List.getElem?_cons_succ] using he c hc
  | triple x y z _ _ _ ih =>
    obtain ⟨i, hi, he⟩ := ih ha
    refine ⟨i + 2, by simp only [List.length_cons]; omega, fun c hc => ?_⟩
    cases c with
    | nil => simp at hc
    | cons j c =>
      simp only [mem_choices, List.length_cons, Nat.succ.injEq] at hc
      simpa only [project, List.getElem?_cons_succ] using he c (mem_choices.mpr hc)

private theorem pair_injective :
    ∀ b : Bool, Function.Injective (fun i : Pick => pair i b (!b) b) := by
  unfold Function.Injective
  decide

/-- Distinct choices give distinct projections of the true row. -/
theorem injective (B : Blocks h t p xs us) :
    Set.InjOn (fun c => project p c (xs.map h)) ↑(choices t) := by
  induction B with
  | nil =>
    intro c hc d hd _
    simp only [mem_coe, mem_choices, List.length_eq_zero_iff] at hc hd
    exact hc.trans hd.symm
  | mark x _ ih =>
    intro c hc d hd he
    exact ih hc hd (List.cons.inj he).2
  | triple x y z hy hz _ ih =>
    intro c hc d hd he
    cases c with
    | nil => simp at hc
    | cons i c =>
      cases d with
      | nil => simp at hd
      | cons j d =>
        simp only [mem_coe, mem_choices, List.length_cons, Nat.succ.injEq] at hc hd
        simp only [List.map_cons, project, hy, hz, List.cons.injEq] at he
        have hij : i = j := pair_injective (h x) (Prod.ext he.1 he.2.1)
        exact congrArg₂ List.cons hij (ih (mem_choices.mpr hc) (mem_choices.mpr hd) he.2.2)

private theorem opposite_count :
    ∀ x y z : Bool, (univ.filter fun i : Pick => (pair i x y z).1 ≠ (pair i x y z).2).card ≤ 2 := by
  decide

/-- No row can give the reserved word under more than two choices per triple. -/
theorem alternating_count (B : Blocks h t p xs us) (g : A → Bool) (b : Bool) :
    ((choices t).filter fun c => Alternates b (project p c (xs.map g))).card ≤ 2 ^ t := by
  induction B generalizing b with
  | nil => exact (card_filter_le ..).trans (by simp [card_choices])
  | mark x _ ih =>
    refine (card_le_card ?_).trans (ih (!b))
    intro c hc
    obtain ⟨hc, ha⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hc, ha.2⟩
  | @triple t p xs us x y z _ _ _ ih =>
    let head := univ.filter fun i : Pick => (pair i (g x) (g y) (g z)).1 ≠ (pair i (g x) (g y) (g z)).2
    let tail := (choices t).filter fun c => Alternates b (project p c (xs.map g))
    let S := (head ×ˢ tail).image (fun q => q.1 :: q.2)
    have hS : S.card ≤ 2 ^ (t + 1) := by
      rw [pow_succ']
      refine card_image_le.trans ?_
      rw [card_product]
      exact Nat.mul_le_mul (opposite_count _ _ _) (ih b)
    refine (card_le_card ?_).trans hS
    intro c hc
    obtain ⟨hc, ha⟩ := mem_filter.mp hc
    cases c with
    | nil => simp at hc
    | cons i c =>
      simp only [mem_choices, List.length_cons, Nat.succ.injEq] at hc
      simp only [List.map_cons, project, Alternates, Bool.not_not] at ha
      refine mem_image.mpr ⟨(i, c), mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [ha.1, ha.2.1]
        cases b <;> decide
      · exact mem_filter.mpr ⟨mem_choices.mpr hc, ha.2.2⟩

end Blocks
end UnlabeledCompression
