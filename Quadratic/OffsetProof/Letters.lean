import Quadratic.OffsetProof.Report

/-!
# Enumerating the remaining letters for blocks with B distinct witnesses

The decoder knows each candidate list from the retained sites. We use its
entire length in bits. Sparsity bounds their sum without a per-block maximum.
-/

open Finset ShortRecords.Sample Quadratic.MaskProof
open scoped Classical

noncomputable section

namespace Quadratic.OffsetProof.Problem

variable {q k m L B C M : ℕ} {I K : Type} [Field K] [Fintype K]
variable (Q : Problem q k m L I K)

def full (B : ℕ) (A : Finset I) := Q.J.filter fun j => #(Q.read A j) = B

def pool (B : ℕ) (A : Finset I) :=
  tagged (Q.full B A) fun j => Q.D.candidates Q.T Q.g j (Q.read A j)

def names (B : ℕ) (A : Finset I) (x : Letters q k m) :=
  (Q.full B A).image fun j => (j,x j)

def Sparse (B C M : ℕ) :=
  ∀ R ⊆ Q.J, ∀ H : Fin q → Finset (K × K),
    (∀ i ∈ R, #(H i) = B ∧ ∀ f ∈ H i, f.1 ≠ 0) →
      ∑ i ∈ R, #(Q.D.candidates Q.T Q.g i (H i)) ≤ C*M

theorem pool_contains {x : Letters q k m} {S A : Finset I} (h : Q.Report B M x S A) :
    Q.names B A x ⊆ Q.pool B A := by
  intro p hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  refine mem_tagged.mpr ⟨hj,?_⟩
  simp only [Masks.candidates,mem_filter,mem_univ,true_and]
  intro F hF
  exact (Q.hit_mem ((h.2 _ (mem_filter.mp hj).1).1 hF)).2

theorem pool_small (hD : Q.Sparse B C M)
    {x : Letters q k m} {S A : Finset I} (h : Q.Report B M x S A) :
    #(Q.pool B A) ≤ C*M := by
  rw [pool,card_tagged]
  refine hD (Q.full B A) (filter_subset _ _) (Q.read A) ?_
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  exact ⟨he,fun F hF => (Q.hit_mem ((h.2 _ hj).1 hF)).1⟩

theorem letter_code (hD : Q.Sparse B C M)
    (A : Finset I) :
    Code (Refine (fun _ _ => True) (Q.Report B M) A)
      (fun x _ V => V = Q.names B A x) (C*M) := by
  by_cases hc : #(Q.pool B A) ≤ C*M
  · refine Code.finite (Q.pool B A).powerset ?_ ?_
    · rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide) hc
    exact fun x _ h => ⟨Q.names B A x,mem_powerset.mpr (Q.pool_contains h.2),rfl⟩
  exact Code.one ∅ fun _ _ h => (hc (Q.pool_small hD h.2)).elim

omit [Field K] in
theorem letter_eq {x y : Letters q k m} {A : Finset I} (h : Q.names B A x = Q.names B A y)
    {j : Fin q} (hj : j ∈ Q.J) (hc : #(Q.read A j) = B) : x j = y j := by
  have hm : (j,x j) ∈ Q.names B A x := mem_image_of_mem _ (mem_filter.mpr ⟨hj,hc⟩)
  rw [h] at hm
  obtain ⟨j',_,he⟩ := mem_image.mp hm
  obtain ⟨rfl,he⟩ := Prod.mk.inj he
  exact he.symm

end Quadratic.OffsetProof.Problem

end
