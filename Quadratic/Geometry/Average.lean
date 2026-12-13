import Quadratic.Geometry.Fraction
import Quadratic.Geometry.Scale

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic

open MutualTests (NonClashing)

variable {n k : ℕ} {Y : Finset (Finset (Fin n))}

theorem Fraction.total (T : Y → Finset (Fin n))
    (h : #{x | #(T x) < k + 1} * 2^(k^2) ≤ #Y * (k * k^10 + 1)) :
    Fraction Y k T := by
  refine ⟨h,?_⟩
  let L := univ.filter (fun x : Y => ¬#(T x) < k+1)
  let S := univ.filter (fun x : Y => #(T x) < k+1)
  have he : #L + #S = #Y := by
    have := card_filter_add_card_filter_not (s := univ) (fun x : Y => #(T x) < k+1)
    rw [add_comm]
    simpa only [card_univ,Fintype.card_coe] using this
  have hc : #Y * (2^(k^2) - (k * k^10 + 1)) ≤ #L * 2^(k^2) := by
    rw [Nat.mul_sub,Nat.sub_le_iff_le_add]
    calc
      _ = #L * 2^(k^2) + #S * 2^(k^2) := by rw [← add_mul,he]
      _ ≤ _ := Nat.add_le_add_left h _
  have hs : #L * (k+1) ≤ ∑ x, #(T x) := by
    calc
      _ = ∑ _ ∈ L, (k+1) := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ x ∈ L, #(T x) := sum_le_sum fun _ hx => le_of_not_gt (mem_filter.mp hx).2
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  rw [mul_right_comm]
  apply (Nat.mul_le_mul_right (k+1) hc).trans
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ hs

variable {F X Z : Type} [Field F] [Fintype F] [Fintype X] [Nonempty X]
  [Fintype Z] [DecidableEq Z] {f : X → Z → Prop} {d A : ℕ}

theorem Mobile.bounds (h : Mobile f k (k^10) F) (hf : Fintype.card F = 2^(k^2))
    (hs : Sharp f (k+1)) (hu : MutualTests.Unlabeled (family f) A) (ha : A + 1 ≤ d) :
    ∃ (n : ℕ) (C : Finset (Finset (Fin n))),
      Bounds C d (k+1) ∧ (∀ T : C → Finset (Fin n), NonClashing T → Fraction C k T) := by
  let e := Fintype.equivFin (Site d Z)
  have hp := Copies.sharp d (Nat.succ_pos k) hs
  have hb := hp.standardBounds (Copies.shatter d f) (Copies.ordinary hu ha) e
  refine ⟨_,_,hb,fun T ht => Fraction.total T ?_⟩
  have hc := (h.copy d).count hp e T ht
  rwa [hf] at hc

theorem Rule.fraction_bounds (hn : 4 ≤ n) (ha : cost A + 1 ≤ d)
    (hs : ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 2^((depth n)^2) →
      ∃ R : Rule (depth n) (copies n) F, R.Short A) :
    ∃ (t : ℕ) (C : Finset (Finset (Fin t))), Bounds C d (depth n+1) ∧
      (∀ T : C → Finset (Fin t), NonClashing T → Fraction C (depth n) T) := by
  let K := GaloisField 2 ((depth n)^2)
  let : Fintype K := Fintype.ofFinite K
  have hne : 0 < n := by omega
  have hf : Fintype.card K = 2 ^ (depth n)^2 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ (by unfold depth;positivity)]
  let : NeZero (copies n) := ⟨by unfold copies depth;positivity⟩
  obtain ⟨R,hr⟩ := hs K hf
  obtain ⟨hl,hc⟩ := sizes hn
  let code := (Function.Embedding.nonempty_of_card_le (hc.trans hf.ge)).some
  obtain ⟨W,_,_,s,D,B,hp,hb,hd⟩ := stages R code (depth n) le_rfl
  have hmob : Mobile s.bit (depth n) (copies n) K := ⟨B,hb.pick⟩
  exact hmob.bounds hf (Stage.sharp hp hb (hl.trans_eq hf.symm)) (hd.menu hr).unlabeled ha

end Quadratic

end
