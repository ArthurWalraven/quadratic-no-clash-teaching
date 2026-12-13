import GraphTeaching.Dimensions
import GraphTeaching.Auxiliary.Samples
import MutualTests.CodePadding

/-!
# Full-cube padding

The graph core is the slice in which every new coordinate is zero. Restriction
to this slice and projection to the old locations preserve the no-clash
condition. In the other direction an unlabeled message needs only the new
locations observed to be positive.
-/

open Finset NQT
open MutualTests (nctd NonClashing Unlabeled Menu binary)
open UnlabeledCompression (HasLabeledCompression HasUnlabeledCompression)

namespace GraphTeaching

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {C : Finset (Finset α)} {A : ℕ}

theorem shatters_cube (S : Finset (α ⊕ β)) :
    (pad C β).Shatters S ↔ C.Shatters S.toLeft := by
  constructor
  · intro hs W hw
    obtain ⟨z, hz, he⟩ := hs (show W.disjSum (∅ : Finset β) ⊆ S from
      disjSum_subset.2 ⟨hw, empty_subset _⟩)
    exact ⟨z.toLeft, mem_pad.1 hz, by rw [← toLeft_inter, he, toLeft_disjSum]⟩
  · intro hs W hw
    obtain ⟨x, hx, he⟩ := hs (toLeft_subset_toLeft hw)
    refine ⟨x.disjSum W.toRight, by simpa using hx, sum_ext ?_ ?_⟩
    · rw [toLeft_inter, toLeft_disjSum, he]
    · rw [toRight_inter, toRight_disjSum, inter_eq_right.2 (toRight_subset_toRight hw)]

theorem teaches_cube {z : Finset (α ⊕ β)} (hz : z ∈ pad C β) (S : Finset (α ⊕ β)) :
    IsTeachingSet (pad C β) z S ↔ IsTeachingSet C z.toLeft S.toLeft ∧ S.toRight = univ := by
  constructor
  · intro hs
    constructor
    · intro x hx he
      have ha := hs (x.disjSum z.toRight) (by simpa using hx)
        (sum_ext (by simp [toLeft_inter, he]) (by simp [toRight_inter]))
      simpa using congrArg toLeft ha
    apply eq_univ_of_forall
    intro i
    by_contra hi
    let y := z.toLeft.disjSum (symmDiff z.toRight {i})
    have he := hs y (by simpa [y] using hz) (sum_ext (by simp [y, toLeft_inter]) (by
      rw [toRight_inter, toRight_inter]
      ext j
      by_cases hj : j = i
      · simp [hj, hi]
      · simp [y, mem_symmDiff, hj]))
    have h := congrArg toRight he
    change (z.toLeft.disjSum (symmDiff z.toRight {i})).toRight = _ at h
    rw [toRight_disjSum] at h
    have := Finset.ext_iff.1 h i
    simp [mem_symmDiff] at this
  · rintro ⟨hl, hr⟩ y hy he
    refine sum_ext (hl _ (mem_pad.1 hy) ?_) ?_
    · simpa only [toLeft_inter] using congrArg toLeft he
    · simpa only [toRight_inter, hr, inter_univ] using congrArg toRight he

def zeroSlice (C : Finset (Finset α)) (β : Type*) [Fintype β] [DecidableEq β] (x : C) :
    pad C β := ⟨x.val.disjSum ∅, by rw [mem_pad, toLeft_disjSum]; exact x.property⟩

theorem restrict_zero {D : pad C β → Finset (α ⊕ β)} (h : NonClashing D) :
    NonClashing (fun x : C => (D (zeroSlice C β x)).toLeft) := by
  intro x y hxy he
  have hn : zeroSlice C β x ≠ zeroSlice C β y := by
    intro hh
    apply hxy
    exact Subtype.ext (by simpa only [zeroSlice, toLeft_disjSum] using congrArg (fun z : pad C β => z.val.toLeft) hh)
  apply h _ _ hn
  apply sum_ext
  · rw [toLeft_inter, toLeft_inter, toLeft_union]
    simpa only [zeroSlice, toLeft_disjSum] using he
  · simp only [zeroSlice, toRight_inter, toRight_disjSum, empty_inter]

theorem nctd_cube (C : Finset (Finset α)) (β : Type*) [Fintype β] [DecidableEq β] :
    nctd C ≤ nctd (pad C β) := by
  apply nctd_lower.2
  intro D hD
  rcases nctd_lower.1 (le_refl (nctd C)) _ (restrict_zero hD) with hz | ⟨x, hx⟩
  · exact .inl hz
  · right
    refine ⟨zeroSlice C β x, hx.trans ?_⟩
    exact (Nat.le_add_right _ _).trans card_toLeft_add_card_toRight.le

theorem nctd_relabel_lower (C : Finset (Finset α)) (f : α ≃ β) :
    nctd C ≤ nctd (relabel f C) := by
  let lift (x : C) : relabel f C := ⟨x.val.map f.toEmbedding, map_mem_relabel.2 x.property⟩
  apply nctd_lower.2
  intro D hD
  let U (x : C) := (D (lift x)).map f.symm.toEmbedding
  have hU : NonClashing U := by
    intro x y hxy he
    have hn : lift x ≠ lift y :=
      fun h => hxy (Subtype.ext (map_inj.1 (congrArg Subtype.val h)))
    apply hD _ _ hn
    have hh := congrArg (Finset.map f.toEmbedding) he
    simp only [U, map_inter, map_union, map_symm_map] at hh
    exact hh
  rcases nctd_lower.1 (le_refl (nctd C)) _ hU with hz | ⟨x, hx⟩
  · exact .inl hz
  · exact .inr ⟨lift x, by simpa only [U, card_map] using hx⟩

theorem unlabeled_cube (hu : Unlabeled C A) (β : Type*) [Fintype β] [DecidableEq β] :
    Unlabeled (pad C β) (A + Fintype.card β) := by
  obtain ⟨D, hD⟩ := hu
  refine ⟨fun U => (D U.toLeft).disjSum U.toRight, fun S z hz => ?_⟩
  obtain ⟨U, hu, hc, he⟩ := hD S.toLeft z.toLeft (mem_pad.1 hz)
  refine ⟨U.disjSum (S.toRight ∩ z.toRight), disjSum_subset.2 ⟨hu, inter_subset_left⟩, ?_, ?_⟩
  · rw [card_disjSum]
    exact Nat.add_le_add hc (card_le_univ _)
  · apply sum_ext
    · simpa only [toLeft_inter, toLeft_disjSum] using he
    · simp [toRight_inter]

omit [Fintype α] in
theorem labeled_without_bits (hu : Unlabeled C A) : HasLabeledCompression (binary C) A 0 := by
  have hm : Menu C A 0 := by
    obtain ⟨D, hD⟩ := hu
    refine ⟨fun U => {D U}, fun U => by simp, fun S x hx => ?_⟩
    obtain ⟨U, hu, hc, he⟩ := hD S x hx
    exact ⟨U, hu, hc, D U, mem_singleton_self _, he⟩
  exact hm.labeled_scheme

theorem unlabeled_lower (h : HasUnlabeledCompression (binary C) A) : C.vcDim ≤ A := by
  obtain ⟨D, he⟩ := MutualTests.unlabeled_of_scheme h
  apply Finset.sup_le
  intro S hs
  by_contra! hsmall
  have hsub : S.powerset ⊆ (S.powerset.erase S).image (fun U => S ∩ D U) := by
    intro W hw
    obtain ⟨x, hx, heq⟩ := mem_shatterer.1 hs (mem_powerset.1 hw)
    obtain ⟨U, hu, hc, hd⟩ := he S x hx
    have hn : U ≠ S := fun he => (hc.trans_lt hsmall).ne (congrArg card he)
    exact mem_image.2 ⟨U, mem_erase.2 ⟨hn, mem_powerset.2 hu⟩, hd.trans heq⟩
  have hlt : #(S.powerset.erase S) < #S.powerset :=
    card_lt_card (erase_ssubset (mem_powerset.2 Subset.rfl))
  exact hlt.not_ge ((card_le_card hsub).trans card_image_le)

theorem labeled_lower {b : ℕ} (h : HasLabeledCompression (binary C) A b) : C.vcDim ≤ 87 * (A + b) :=
  unlabeled_lower (UnlabeledCompression.labeled_to_unlabeled h)

end GraphTeaching
