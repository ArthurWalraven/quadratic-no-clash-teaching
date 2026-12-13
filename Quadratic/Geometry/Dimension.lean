import Quadratic.Geometry.Collision
import Quadratic.Geometry.Menu
import Quadratic.Geometry.Goal

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic

open MutualTests (nctd)
open GraphTeaching

variable {X Y : Type} [Fintype Y] [DecidableEq Y] {f : X → Y → Prop}
  {x y : X} {r : ℕ}

omit [DecidableEq Y] in
theorem Sharp.injective (h : Sharp f r) : Function.Injective (row f) := by
  intro x y he
  obtain ⟨U,_,hp,ht⟩ := h.positive y
  exact ht _ fun i hi => mem_row.mp (he.symm ▸ (mem_row.mpr (hp i hi) : i ∈ row f y))

theorem Match.inter {U : Finset Y} (h : Match f x y U) :
    row f x ∩ U = row f y ∩ U := by
  apply inter_eq_inter_iff.mpr
  intro i hi
  simp only [mem_row,h i hi]

variable [Fintype X]

theorem Sharp.positive_family (h : Sharp f r) (z : Finset Y) (hz : z ∈ family f) :
    teachingDim (family f) z = r ∧ ∃ U ⊆ z, #U = r ∧ IsTeachingSet (family f) z U := by
  obtain ⟨x,rfl⟩ := mem_family.mp hz
  obtain ⟨U,hc,hp,ht⟩ := h.positive x
  have hs : U ⊆ row f x := fun _ hi => mem_row.mpr (hp _ hi)
  have he : IsTeachingSet (family f) (row f x) U := by
    intro w hw he
    obtain ⟨y,rfl⟩ := mem_family.mp hw
    exact congrArg (row f) (ht y (fun i hi =>
      mem_row.mp ((inter_eq_inter_iff.mp he i hi).mpr (hs hi))))
  refine ⟨teachingDim_eq ⟨U,he,hc.le⟩ ?_,U,hs,hc,he⟩
  intro S ht
  by_contra! hsmall
  obtain ⟨y,hne,hy⟩ := h.rival x _ hsmall
  exact hne (h.injective (ht _ (row_mem _ _) hy.inter))

theorem Sharp.lower (h : Sharp f r) : r ≤ nctd (family f) := by
  apply nctd_lower.mpr
  intro T ht
  right
  by_contra! hsmall
  let c (x : X) : family f := ⟨row f x,row_mem _ _⟩
  obtain ⟨x,y,hne,hx,hy⟩ := h.clash (fun x => T (c x)) (fun x => hsmall _)
  have hn : c x ≠ c y := fun he => hne (h.injective (congrArg Subtype.val he))
  apply ht _ _ hn
  change row f x ∩ _ = row f y ∩ _
  rw [inter_union_distrib_left,inter_union_distrib_left,hx.inter,hy.inter.symm]

theorem Sharp.relabel {Z : Type} [DecidableEq Z] (h : Sharp f r) (e : Y ≃ Z)
    (z : Finset Z) (hz : z ∈ NQT.relabel e (family f)) :
    teachingDim (NQT.relabel e (family f)) z = r ∧
      ∃ U ⊆ z, #U = r ∧ IsTeachingSet (NQT.relabel e (family f)) z U := by
  obtain ⟨x,hx,rfl⟩ := exists_of_mem_relabel hz
  obtain ⟨ht,U,hs,hc,he⟩ := h.positive_family x hx
  exact ⟨(teachingDim_relabel _ _ _).trans ht,U.map e.toEmbedding,
    map_subset_map.mpr hs,(card_map _).trans hc,(isTeachingSet_relabel _ _ _ _).mpr he⟩

end Quadratic

end
