import OrdinaryRecords.Code
import Quadratic.Offsets

/-!
# Encoding interval membership on an observed set

For each named key record the two extreme observed offsets in the interval.
An empty intersection contributes no sites. The decoder groups the extremes
using the public keys, so ties in the offset order need no tie-breaking bits.
-/

open Finset ShortRecords.Sample
open scoped Classical

noncomputable section

namespace Quadratic.OffsetProof

variable {I X : Type}

def Enclosed (key : I → X) (t : I → ℕ) (U : Finset I) (i : I) :=
  ∃ j ∈ U, ∃ l ∈ U, key j = key i ∧ key l = key i ∧ t j ≤ t i ∧ t i ≤ t l

theorem extremes [DecidableEq X] (key : I → X) (t : I → ℕ) (P : I → Prop)
    (convex : ∀ i j l, key j = key i → key l = key i → t j ≤ t i → t i ≤ t l →
      P j → P l → P i) (A S : Finset I) :
    ∃ U ⊆ S, #U ≤ 2 * #A ∧ ∀ i ∈ S, key i ∈ A.image key → (P i ↔ Enclosed key t U i) := by
  let Z (a : A) := S.filter fun i => key i = key a.val ∧ P i
  have two (a : A) :
      ∃ V ⊆ Z a, #V ≤ 2 ∧ ∀ i ∈ Z a, ∃ j ∈ V, ∃ l ∈ V, t j ≤ t i ∧ t i ≤ t l := by
    rcases (Z a).eq_empty_or_nonempty with h|h
    · exact ⟨∅,empty_subset _,by simp,by simp [h]⟩
    obtain ⟨j,hj,hmin⟩ := (Z a).exists_min_image t h
    obtain ⟨l,hl,hmax⟩ := (Z a).exists_max_image t h
    refine ⟨{j,l},insert_subset hj (singleton_subset_iff.mpr hl),?_,?_⟩
    · exact (card_insert_le _ _).trans_eq (by simp)
    exact fun i hi => ⟨j,by simp,l,by simp,hmin i hi,hmax i hi⟩
  choose V hv hc he using two
  let U := univ.biUnion V
  have hU (i) (hi : i ∈ U) : i ∈ S ∧ P i := by
    obtain ⟨a,_,hm⟩ := mem_biUnion.mp hi
    have hh := mem_filter.mp (hv a hm)
    exact ⟨hh.1,hh.2.2⟩
  refine ⟨U,fun i hi => (hU i hi).1,?_,?_⟩
  · simpa only [card_univ,Fintype.card_coe,Nat.mul_comm] using
      Code.union_bound univ V (fun a _ => hc a)
  intro i hi ha
  constructor
  · intro hp
    obtain ⟨a,ha,heq⟩ := mem_image.mp ha
    let a' : A := ⟨a,ha⟩
    obtain ⟨j,hj,l,hl,hm,hn⟩ := he a' i (mem_filter.mpr ⟨hi,heq.symm,hp⟩)
    exact ⟨j,mem_biUnion.mpr ⟨a',mem_univ _,hj⟩,l,mem_biUnion.mpr ⟨a',mem_univ _,hl⟩,
      (mem_filter.mp (hv a' hj)).2.1.trans heq,(mem_filter.mp (hv a' hl)).2.1.trans heq,hm,hn⟩
  rintro ⟨j,hj,l,hl,heq,heq',hm,hn⟩
  exact convex i j l heq heq' hm hn (hU _ hj).2 (hU _ hl).2

theorem representatives [DecidableEq X] (F : I → X) (S : Finset I) (G : Finset X)
    (h : G ⊆ S.image F) : ∃ U ⊆ S, #U ≤ #G ∧ U.image F = G := by
  choose r hr he using fun a : G => mem_image.mp (h a.property)
  refine ⟨univ.image r,image_subset_iff.mpr (fun a _ => hr a),?_,?_⟩
  · simpa only [card_univ,Fintype.card_coe] using card_image_le (s := univ) (f := r)
  ext a
  constructor
  · intro ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact (he x).symm ▸ x.property
  intro ha
  exact mem_image.mpr ⟨_,mem_image_of_mem r (mem_univ ⟨a,ha⟩),he ⟨a,ha⟩⟩

end Quadratic.OffsetProof

end
