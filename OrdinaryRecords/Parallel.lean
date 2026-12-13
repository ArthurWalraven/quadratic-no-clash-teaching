import OrdinaryRecords.Code

open Finset Filter
open scoped Classical

noncomputable section

namespace ShortRecords.Sample

variable {I α β ι Θ : Type} {n : ℕ}

namespace Code

theorem parallel [Nonempty β] (D : Domain I α) (J : Finset ι) (index : α → ι)
    (test : ι → Θ → α → β) (param : I → ι → Θ) (h : ∀ j ∈ J, Packet (test j) n n) :
    Code D (fun x S y => ∀ i ∈ S, index i ∈ J → y i = test (index i) (param x (index i)) i :
      Output I α (α → β)) (#J*n) := by
  let fibre := fun (S : Finset α) (j : J) => S.filter fun i => index i = j.val
  choose M hm hc using fun j : J => h j.val j.property
  let read := fun (y : J → α → β) i => if H : index i ∈ J then y ⟨_,H⟩ i else Classical.arbitrary β
  let menu := fun U => (Fintype.piFinset (fun j : J => M j (fibre U j))).image read
  refine ⟨menu,?_,?_⟩
  · intro U
    refine card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    have hh := prod_le_prod' (s := (univ : Finset J))
      (fun j _ => hm j (fibre U j))
    rwa [prod_const,card_univ,Fintype.card_coe,← pow_mul,Nat.mul_comm n] at hh
  intro x S _
  choose U hu hU y hy he using fun j : J => hc j (param x j.val) (fibre S j)
  let W := univ.biUnion U
  have hw : W ⊆ S := biUnion_subset.mpr fun j _ => (hu j).trans (filter_subset _ _)
  have hc : #W ≤ #J*n := by
    simpa only [card_univ,Fintype.card_coe] using union_bound univ U (fun j _ => hU j)
  have hh (j : J) : fibre W j = U j := by
    ext i
    constructor
    · intro hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      obtain ⟨k,_,hk⟩ := mem_biUnion.mp hi
      have hkj : k = j := Subtype.ext (((mem_filter.mp (hu k hk)).2).symm.trans he)
      exact hkj ▸ hk
    · intro hi
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_univ _,hi⟩,(mem_filter.mp (hu _ hi)).2⟩
  refine ⟨W,hw,hc,read y,mem_image_of_mem _
    (Fintype.mem_piFinset.mpr fun j => by rw [hh];exact hy j),?_⟩
  intro i hi hj
  rw [show read y i = y ⟨_,hj⟩ i from dif_pos hj]
  exact he ⟨_,hj⟩ i (mem_filter.mpr ⟨hi,rfl⟩)

theorem all [Nonempty β] [Fintype ι] (D : Domain I α) (index : α → ι)
    (test : ι → Θ → α → β) (param : I → ι → Θ) (h : ∀ j, Packet (test j) n n) :
    Code D (Predict fun x i => test (index i) (param x (index i)) i) (Fintype.card ι*n) := by
  have hh := parallel D univ index test param (fun j _ => h j)
  rw [card_univ] at hh
  exact hh.relax (fun _ _ _ _ he i hi => he i hi (mem_univ _))

theorem chain [Fintype ι] (D : Domain I α) (index : α → ι) (t : α → ℕ)
    (f : I → α → Prop)
    (hf : ∀ x i j, index i = index j → t i ≤ t j → f x j → f x i) :
    Code D (Predict fun x i => decide (f x i)) (Fintype.card ι) := by
  let R : Output I α (Finset α) := fun x S U =>
    ∀ i ∈ S, f x i ↔ ∃ j ∈ U, index i = index j ∧ t i ≤ t j
  have h : Code D R (Fintype.card ι) := by
    apply subset
    intro x S _
    let J := (S.filter (f x)).image index
    let B := fun j : J => S.filter fun i => f x i ∧ index i = j.val
    have hh (j : J) : (B j).Nonempty := by
      obtain ⟨i,hi,he⟩ := mem_image.mp j.property
      exact ⟨i,mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2,he⟩⟩
    choose p hp hmax using fun j : J => (B j).exists_max_image t (hh j)
    refine ⟨univ.image p,image_subset_iff.mpr (fun j _ => (mem_filter.mp (hp j)).1),
      card_image_le.trans ?_,?_⟩
    · rw [card_univ,Fintype.card_coe]
      exact card_le_univ _
    intro i hi
    constructor
    · intro h
      let j : J := ⟨index i,mem_image_of_mem _ (mem_filter.mpr ⟨hi,h⟩)⟩
      exact ⟨p j,mem_image_of_mem _ (mem_univ _),(mem_filter.mp (hp j)).2.2.symm,
        hmax j i (mem_filter.mpr ⟨hi,h,rfl⟩)⟩
    · rintro ⟨u,hu,he,ht⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp hu
      exact hf _ _ _ he ht (mem_filter.mp (hp j)).2.1
  exact h.map (fun U i => decide (∃ j ∈ U, index i = index j ∧ t i ≤ t j))
    (fun _ _ _ _ hh i hi => decide_eq_decide.mpr (hh i hi).symm)

end Code

end ShortRecords.Sample
