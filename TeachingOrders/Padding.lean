import TeachingOrders.Order
import NearQuadraticTeaching.Padding

open Finset NQT

namespace TeachingOrders

variable {α : Type*} [DecidableEq α] {B r : ℕ} {C : Finset (Finset α)}

/-- Attach a fresh one-hot factor, indexed by its unique positive coordinate. -/
def oneHot (C : Finset (Finset α)) (B : ℕ) : Finset (Finset (α ⊕ Fin B)) :=
  univ.image fun x : C × Fin B => x.1.val.disjSum {x.2}

theorem mem_oneHot {z : Finset (α ⊕ Fin B)} :
    z ∈ oneHot C B ↔ ∃ x ∈ C, ∃ b : Fin B, x.disjSum {b} = z := by
  constructor
  · intro hz
    obtain ⟨⟨x, b⟩, _, rfl⟩ := mem_image.1 hz
    exact ⟨x, x.property, b, rfl⟩
  · rintro ⟨x, hx, b, rfl⟩
    exact mem_image.2 ⟨(⟨x, hx⟩, b), mem_univ _, rfl⟩

theorem mem_oneHot_mk {x : Finset α} (hx : x ∈ C) (b : Fin B) :
    x.disjSum {b} ∈ oneHot C B := mem_oneHot.2 ⟨x, hx, b, rfl⟩

omit [DecidableEq α] in
theorem oneHot_inj : Function.Injective (fun x : C × Fin B => x.1.val.disjSum {x.2}) := by
  rintro ⟨x, b⟩ ⟨y, c⟩ he
  apply Prod.ext
  · apply Subtype.ext
    simpa using congrArg toLeft he
  · simpa using congrArg toRight he

theorem vcDim_oneHot (hC : C.Nonempty) (hB : 2 ≤ B) :
    (oneHot C B).vcDim = C.vcDim + 1 := by
  apply le_antisymm
  · refine Finset.sup_le fun S hS => ?_
    rw [mem_shatterer] at hS
    have hL : C.Shatters S.toLeft := by
      intro t ht
      have hsub : t.disjSum (∅ : Finset (Fin B)) ⊆ S := by
        rw [disjSum_subset]
        exact ⟨ht, empty_subset _⟩
      obtain ⟨z, hz, he⟩ := hS hsub
      obtain ⟨x, hx, b, rfl⟩ := mem_oneHot.1 hz
      exact ⟨x, hx, by simpa only [toLeft_inter, toLeft_disjSum] using congrArg toLeft he⟩
    obtain ⟨z, hz, he⟩ := hS (Subset.refl S)
    obtain ⟨x, _, b, rfl⟩ := mem_oneHot.1 hz
    have hr : S.toRight ∩ {b} = S.toRight := by
      simpa [toRight_inter] using congrArg toRight he
    have hR : S.toRight.card ≤ 1 := by
      rw [← hr]
      exact (card_le_card inter_subset_right).trans (card_singleton b).le
    rw [← card_toLeft_add_card_toRight]
    exact add_le_add hL.card_le_vcDim hR
  · obtain ⟨S, hS, hc⟩ := exists_mem_eq_sup C.shatterer ⟨∅, by simpa using hC⟩ card
    rw [mem_shatterer] at hS
    let a : Fin B := ⟨0, by omega⟩
    let b : Fin B := ⟨1, hB⟩
    have hab : a ≠ b := by
      intro he
      have : (0 : ℕ) = 1 := congrArg Fin.val he
      omega
    have h : (oneHot C B).Shatters (S.disjSum {a}) := by
      intro t ht
      rw [subset_disjSum] at ht
      obtain ⟨x, hx, hL⟩ := hS ht.1
      have hR : ∃ c : Fin B, {a} ∩ ({c} : Finset (Fin B)) = t.toRight := by
        rcases subset_singleton_iff.1 ht.2 with he | he
        · exact ⟨b, by rw [he, singleton_inter_of_notMem (by simpa using hab)]⟩
        · exact ⟨a, by rw [he, inter_self]⟩
      obtain ⟨c, hc⟩ := hR
      refine ⟨_, mem_oneHot_mk hx c, sum_ext ?_ ?_⟩
      · simpa [toLeft_inter] using hL
      · simpa [toRight_inter] using hc
    simpa [vcDim, hc] using h.card_le_vcDim

variable [Fintype α]

/-- The left fiber costs `r`. One further member of the right fiber forces a
test on that side. The two requirements may use different rivals. -/
theorem teaching_oneHot_fibers {x : Finset α} {b : Fin B}
    {D : Finset (Finset α)} {F : Finset (Finset (α ⊕ Fin B))}
    (hC : teachingDim C x = r) (hD : teachingDim D x = r)
    (hsub : F ⊆ oneHot C B) (hL : ∀ y ∈ D, y.disjSum {b} ∈ F)
    (hR : ∃ c, c ≠ b ∧ x.disjSum {c} ∈ F) :
    teachingDim F (x.disjSum {b}) = r + 1 := by
  apply teachingDim_eq
  · obtain ⟨S, hS, hc⟩ := exists_isTeachingSet_card_eq C x
    refine ⟨S.disjSum {b}, ?_, by rw [card_disjSum, card_singleton, hc, hC]⟩
    intro z hz he
    obtain ⟨y, hy, c, rfl⟩ := mem_oneHot.1 (hsub hz)
    have hleft : y ∩ S = x ∩ S := by simpa [toLeft_inter] using congrArg toLeft he
    have hright : ({c} : Finset (Fin B)) ∩ {b} = {b} := by
      simpa [toRight_inter] using congrArg toRight he
    have hb : b = c := by
      have ht : b ∈ ({c} : Finset (Fin B)) ∩ {b} := by rw [hright]; simp
      exact mem_singleton.1 (mem_inter.1 ht).1
    rw [hS _ hy hleft, hb]
  · intro S hS
    have hleft : IsTeachingSet D x S.toLeft := by
      intro y hy he
      have h := hS _ (hL y hy) (sum_ext (by simp [toLeft_inter, he]) (by simp [toRight_inter]))
      simpa using congrArg toLeft h
    have hright : S.toRight.Nonempty := by
      obtain ⟨c, hne, hc⟩ := hR
      by_contra hn
      rw [not_nonempty_iff_eq_empty] at hn
      have h := hS _ hc (sum_ext (by simp [toLeft_inter]) (by simp [toRight_inter, hn]))
      apply hne
      simpa using congrArg toRight h
    rw [← card_toLeft_add_card_toRight, ← hD]
    exact add_le_add (teachingDim_le hleft) (card_pos.2 hright)

end TeachingOrders
