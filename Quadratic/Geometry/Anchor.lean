import MutualTests.Messages

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic

open MutualTests (Unlabeled)

variable {Y : Type} [Fintype Y] [DecidableEq Y] {C : Finset (Finset Y)} {A : ℕ}

/-- An observed positive is enough to force a nonempty message. The
decoder reads the least sent location as a positive, so earlier locations
can be discarded before calling the original encoder. -/
theorem anchored (h : Unlabeled C A) :
    ∃ R : Finset Y → Finset Y, ∀ S : Finset Y, ∀ x ∈ C, (S ∩ x).Nonempty →
      ∃ U ⊆ S, U.Nonempty ∧ #U ≤ A+1 ∧ S ∩ R U = S ∩ x := by
  obtain ⟨D,hD⟩ := h
  let r := Fintype.equivFin Y
  let first (U : Finset Y) (hu : U.Nonempty) := (U.exists_min_image r hu).choose
  let R (U : Finset Y) :=
    if hu : U.Nonempty then
      let i := first U hu
      insert i ((D (U.erase i)).filter fun j => r i < r j)
    else ∅
  refine ⟨R,fun S x hx hn => ?_⟩
  obtain ⟨i,hi,hmin⟩ := (S ∩ x).exists_min_image r hn
  let T := S.filter fun j => r i < r j
  obtain ⟨U,hu,hc,he⟩ := hD T x hx
  have hn : i ∉ U := fun hi => (lt_irrefl _ (mem_filter.mp (hu hi)).2)
  have hf : first (insert i U) (insert_nonempty _ _) = i := by
    obtain ⟨hj,hj'⟩ := ((insert i U).exists_min_image r (insert_nonempty _ _)).choose_spec
    rcases mem_insert.mp hj with he | hj
    · exact he
    exact ((mem_filter.mp (hu hj)).2.not_ge (hj' i (mem_insert_self _ _))).elim
  have hr : R (insert i U) = insert i ((D U).filter fun j => r i < r j) := by
    simp only [R,dif_pos (insert_nonempty i U),hf,erase_insert hn]
  refine ⟨insert i U,insert_subset_iff.mpr ⟨(mem_inter.mp hi).1,
    hu.trans (filter_subset _ _)⟩,insert_nonempty _ _,(card_insert_le _ _).trans
      (Nat.succ_le_succ hc),?_⟩
  rw [hr]
  ext j
  rw [mem_inter,mem_inter]
  refine and_congr_right fun hj => ?_
  by_cases hji : j = i
  · subst j
    exact iff_of_true (mem_insert_self _ _) (mem_inter.mp hi).2
  rw [mem_insert,or_iff_right hji,mem_filter]
  constructor
  · rintro ⟨hd,hlt⟩
    have hmem : j ∈ T ∩ D U := mem_inter.mpr ⟨mem_filter.mpr ⟨hj,hlt⟩,hd⟩
    exact (mem_inter.mp (he ▸ hmem : j ∈ T ∩ x)).2
  intro hm
  have hlt : r i < r j := lt_of_le_of_ne (hmin j (mem_inter.mpr ⟨hj,hm⟩))
    (fun h => hji (r.injective h.symm))
  have hmem : j ∈ T ∩ x := mem_inter.mpr ⟨mem_filter.mpr ⟨hj,hlt⟩,hm⟩
  exact ⟨(mem_inter.mp (he.symm ▸ hmem : j ∈ T ∩ D U)).2,hlt⟩

end Quadratic

end
