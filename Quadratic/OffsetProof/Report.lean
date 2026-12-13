import Quadratic.MaskProof.Sparse
import Quadratic.OffsetProof.Model

/-!
# Naming up to B distinct hitting maps in each block
-/

open Finset ShortRecords.Sample Quadratic.MaskProof
open scoped Classical

noncomputable section

namespace Quadratic.OffsetProof.Problem

variable {q k m L B M : ℕ} {I K : Type} [Field K] [Fintype K]
variable (Q : Problem q k m L I K)

def read (A : Finset I) (j : Fin q) :=
  univ.filter fun F => (j,F) ∈ A.image Q.key

def hits (x : Letters q k m) (S : Finset I) (j : Fin q) :=
  (S.filter fun i => Q.b i = j ∧ (Q.f i).1 ≠ 0 ∧ Q.hit x i).image Q.f

def Report (B M : ℕ) (x : Letters q k m) (S A : Finset I) :=
  #A ≤ B*M ∧ ∀ j ∈ Q.J, Q.read A j ⊆ Q.hits x S j ∧
    (#(Q.read A j) = B ∨ Q.hits x S j ⊆ Q.read A j)

theorem report_code (B : ℕ) (hj : #Q.J ≤ M) :
    Code (fun _ _ => True) (Q.Report B M) (B*M) := by
  apply Code.subset
  intro x S _
  choose H sub card using fun j => exists_subset_card_eq
    (min_le_right B (#(Q.hits x S j)))
  let G := tagged Q.J H
  have hc : #G ≤ B*M := by
    rw [show G = tagged Q.J H from rfl,card_tagged]
    have h (j : Fin q) (_ : j ∈ Q.J) : #(H j) ≤ B := (card j).trans_le (min_le_left _ _)
    refine (sum_le_sum h).trans ?_
    rw [sum_const,smul_eq_mul,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hj
  have hs : G ⊆ S.image Q.key := by
    rintro ⟨j,F⟩ h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub j (mem_tagged.mp h).2)
    obtain ⟨hS,hj,_,_⟩ := mem_filter.mp hi
    exact mem_image.mpr ⟨i,hS,Prod.ext hj rfl⟩
  obtain ⟨A,ha,hA,he⟩ := representatives Q.key S G hs
  refine ⟨A,ha,hA.trans hc,hA.trans hc,?_⟩
  intro j hj
  have hr : Q.read A j = H j := by
    ext F
    simp [read, he, G, mem_tagged, hj]
  rw [hr]
  refine ⟨sub j,?_⟩
  rcases le_total B (#(Q.hits x S j)) with h|h
  · exact Or.inl ((card j).trans (min_eq_left h))
  have ee := eq_of_subset_of_card_le (sub j) ((card j).trans (min_eq_right h)).symm.le
  exact Or.inr ee.symm.subset

omit [Fintype K] in
theorem hit_mem {x : Letters q k m} {S : Finset I} {j : Fin q} {F : K × K}
    (h : F ∈ Q.hits x S j) :
    F.1 ≠ 0 ∧ Q.D.blocked Q.T Q.g (affine F (Q.D.code j (x j))) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨_,rfl,hf,c,hc,_,_,_,hh⟩ := mem_filter.mp hi
  exact ⟨hf,c,hc,hh⟩

theorem named {x : Letters q k m} {S A : Finset I} (h : Q.Report B M x S A)
    {i : I} (hi : i ∈ S) (hj : Q.b i ∈ Q.J) (hf : (Q.f i).1 ≠ 0)
    (hs : #(Q.read A (Q.b i)) ≠ B) (hh : Q.hit x i) :
    Q.key i ∈ A.image Q.key := by
  have hm : Q.f i ∈ Q.hits x S (Q.b i) :=
    mem_image_of_mem _ (mem_filter.mpr ⟨hi,rfl,hf,hh⟩)
  exact (mem_filter.mp (((h.2 _ hj).2.resolve_left hs) hm)).2

end Quadratic.OffsetProof.Problem

end
