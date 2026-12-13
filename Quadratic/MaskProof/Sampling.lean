import Quadratic.MaskProof.Exposure
import ShortRecords.Table.Threshold

/-!
# Joint trials for the field codes and the table of forbidden colors

The outside index of the table is a color. For fixed codes the table test on
the images only uses one independent row per distinct output color.
-/

open Finset ShortRecords.Table
open scoped Classical

noncomputable section

namespace Quadratic.MaskProof

abbrev Pair (q m : ℕ) := Fin q × Fin m
abbrev Slot (q k m : ℕ) := Fin q × Letter k m
abbrev Row (q m : ℕ) := Fin q → Fin m → Fin q
abbrev Grid (q m : ℕ) (K : Type) := K → Row q m

variable {q k m B s M : ℕ} {K I : Type}

def forbidden (U : Finset (Pair q m)) (w : Row q m) :=
  ∃ i ∈ U, ¬ vote q (w i.1 i.2)

variable [NeZero q]

theorem forbidden_le {U : Finset (Pair q m)} (hu : #U ≤ M) :
    pr (forbidden U) ≤ M * rate q q := by
  refine (pr_exists_le U (fun i (w : Row q m) => ¬vote q (w i.1 i.2))
    (p := rate q q) ?_).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hu)
      (rate_nonneg q q))
  intro i _
  rw [pr_at i.1 (fun v : Fin m → Fin q => ¬vote q (v i.2)),
    pr_at i.2 (fun v : Fin q => ¬vote q v)]
  exact (missing_le _ _).trans (fraction_le _ _)

variable [Field K] [Fintype K] [Fintype I] [DecidableEq I]

def allHit (U : Finset (Pair q m)) (H : I → Finset (K × K)) (S : Finset I)
    (w : (I → K) × Grid q m K) : Prop :=
  ∀ y ∈ outputs H S w.1, forbidden U (w.2 y)

theorem allHit_pr {U : Finset (Pair q m)} {H : I → Finset (K × K)} {S : Finset I}
    {ρ : ℝ} (hu : #U ≤ M) (h : Valid B H S) (hs : #S ≤ s)
    (hl : M * rate q q ≤ ρ) (hr : ρ ≤ 1) :
    pr (allHit U H S) ≤ ((B : ℝ)^2 * (s + 1) / Fintype.card K + ρ^B) ^ #S := by
  have hp := (forbidden_le hu).trans hl
  rw [pr_pair]
  refine le_trans (avg_le ?_) (outputs_avg ((pr_nonneg _).trans hp) hr h hs)
  intro A
  dsimp only [allHit]
  rw [pr_all (outputs H S A) (fun _ => forbidden U), prod_const]
  exact pow_le_pow_left₀ (pr_nonneg _) hp _

theorem collision_pr (I K : Type) [Fintype I] [DecidableEq I] [Field K] [Fintype K] :
    pr (fun A : I → K => ¬Function.Injective A) ≤
      (Fintype.card I : ℝ)^2 * (1 / Fintype.card K) := by
  let E (p : I × I) (A : I → K) := p.1 ≠ p.2 ∧ A p.1 = A p.2
  have sub (A : I → K) (h : ¬Function.Injective A) : ∃ p ∈ univ, E p A := by
    unfold Function.Injective at h
    push Not at h
    obtain ⟨i,j,he,hn⟩ := h
    exact ⟨(i,j),mem_univ _,hn,he⟩
  refine (pr_le sub).trans ?_
  have h (p) (_ : p ∈ univ) : pr (E p) ≤ 1 / Fintype.card K := by
    rw [pr_redraw p.1, ← avg_const (X := I → K) (1 / (Fintype.card K : ℝ))]
    apply avg_le
    intro A
    refine le_trans (pr_le (Q := fun x => x = A p.2) ?_) ?_
    · intro x hx
      simpa only [Function.update_self,Function.update_of_ne (Ne.symm hx.1)] using hx.2
    rw [pr_card]
    have he : (univ.filter fun x => x = A p.2) = {A p.2} := by ext; simp
    rw [he, card_singleton, Nat.cast_one]
  simpa only [card_univ, Fintype.card_prod, Nat.cast_mul, sq] using pr_exists_le univ E h

end Quadratic.MaskProof

end
