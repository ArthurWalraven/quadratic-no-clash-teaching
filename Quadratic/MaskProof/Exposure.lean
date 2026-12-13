import Quadratic.MaskProof.Collisions

/-!
# Exposing the codes one at a time
-/

open Finset ShortRecords.Table
open scoped Classical

noncomputable section

namespace Quadratic.MaskProof

variable {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I] {B s : ℕ}

theorem avg_redraw (j : I) (f : (I → K) → ℝ) :
    avg f = avg (fun a : I → K => avg fun x => f (Function.update a j x)) := by
  let swap : (I → K) × K → (I → K) × K :=
    fun p => (Function.update p.1 j p.2, p.1 j)
  have hs : Function.Involutive swap := fun p => by simp [swap]
  let e : (I → K) × K ≃ (I → K) × K := ⟨swap, swap, hs, hs⟩
  have hh : avg (fun p : (I → K) × K => f p.1) = avg f := by
    rw [avg_pair]
    exact avg_congr fun x => avg_const (X := K) (f x)
  rw [← hh, ← avg_equiv e, avg_pair]
  rfl

def outputs (H : I → Finset (K × K)) (S : Finset I) (A : I → K) : Finset K :=
  S.biUnion fun i => output (H i) (A i)

def Valid (B : ℕ) (H : I → Finset (K × K)) (S : Finset I) :=
  ∀ i ∈ S, #(H i) = B ∧ ∀ f ∈ H i, f.1 ≠ 0

variable {H : I → Finset (K × K)} {S : Finset I}

omit [Fintype K] [Fintype I] [DecidableEq I] in
theorem outputs_size (h : Valid B H S) (hs : #S ≤ s) (A : I → K) :
    #(outputs H S A) ≤ s * B := by
  refine card_biUnion_le.trans ?_
  have h₁ (i) (hi : i ∈ S) : #(output (H i) (A i)) ≤ B :=
    card_image_le.trans_eq (h i hi).1
  simpa only [sum_const, smul_eq_mul] using
    (sum_le_sum h₁).trans (show (∑ _ ∈ S, B) ≤ s * B from by simpa using Nat.mul_le_mul_right B hs)

omit [Fintype K] [Fintype I] in
theorem outputs_step {i : I} (hi : i ∉ S) (A : I → K) (x : K) :
    outputs H (insert i S) (Function.update A i x) = output (H i) x ∪ outputs H S A := by
  rw [outputs, biUnion_insert, Function.update_self]
  congr 1
  exact biUnion_congr rfl fun j hj => by
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]

theorem outputs_avg {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) (h : Valid B H S) (hs : #S ≤ s) :
    avg (fun A => ρ ^ #(outputs H S A)) ≤
      ((B : ℝ)^2 * (s + 1) / Fintype.card K + ρ^B) ^ #S := by
  induction S using Finset.induction_on with
  | empty => simp [outputs, avg_const]
  | @insert i S hi ih =>
    have hv : Valid B H S := fun j hj => h j (mem_insert_of_mem hj)
    rw [card_insert_of_notMem hi] at hs ⊢
    have hs' : #S ≤ s := by omega
    rw [avg_redraw i, pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hv hs') (by positivity))
    rw [← avg_mul]
    apply avg_le
    intro A
    simp only [outputs_step hi]
    have hm := h i (mem_insert_self _ _)
    exact avg_fresh hm.1 (outputs_size hv hs' A) hm.2 hρ hr

end Quadratic.MaskProof

end
