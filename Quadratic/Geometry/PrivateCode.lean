import Quadratic.Geometry.Private
import Quadratic.Geometry.Anchor

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic.Copies

open MutualTests (Unlabeled)

variable {X Y : Type} [Fintype Y] [DecidableEq Y] {d A : ℕ}

def decode (R : Finset Y → Finset Y) (U : Finset (Site d Y)) :=
  if ho : ∃ a, (block a U).Nonempty then
    let a := ho.choose
    row (bit d (fun V i => i ∈ (V : Finset Y))) (a,R (block a U))
  else U

theorem read_private (R : Finset Y → Finset Y) (a : Owner d) (U : Finset Y)
    (hu : U.Nonempty) :
    decode R (U.image (priv a)) = row (bit d (fun V i => i ∈ (V : Finset Y))) (a,R U) := by
  have he : block a (U.image (priv a)) = U := by
    ext i
    simp [priv]
  have ho : ∃ b, (block b (U.image (priv a))).Nonempty := ⟨a,by rwa [he]⟩
  have ha : ho.choose = a := by
    obtain ⟨i,hi⟩ := ho.choose_spec
    obtain ⟨j,_,hj⟩ := mem_image.mp (mem_block.mp hi)
    exact (Prod.mk.inj (Sum.inr.inj hj)).1.symm
  simp only [decode,dif_pos ho,ha,he]

theorem read_shared (R : Finset Y → Finset Y) (S : Finset (Site d Y)) (a : Owner d) :
    decode R (S ∩ (a.disjSum ∅)) = S ∩ (a.disjSum ∅) := by
  refine dif_neg ?_
  rintro ⟨b,i,hi⟩
  have := (mem_inter.mp (mem_block.mp hi)).2
  simp [priv] at this

variable [Fintype X] {f : X → Y → Prop}

theorem ordinary (h : Unlabeled (family f) A) (ha : A+1 ≤ d) :
    Unlabeled (family (bit d f)) d := by
  obtain ⟨R,hR⟩ := anchored h
  refine ⟨decode R,fun S z hz => ?_⟩
  obtain ⟨⟨a,x⟩,rfl⟩ := mem_family.mp hz
  by_cases hn : (block a S ∩ row f x).Nonempty
  · obtain ⟨U,hu,hne,hc,he⟩ := hR _ _ (row_mem f x) hn
    refine ⟨U.image (priv a),image_subset_iff.mpr (fun _ hi => mem_block.mp (hu hi)),
      card_image_le.trans (hc.trans ha),?_⟩
    rw [read_private R a U hne]
    ext i
    rw [mem_inter,mem_inter,mem_row,mem_row]
    refine and_congr_right (fun hi => ?_)
    rcases i with j | ⟨b,i⟩
    · exact Iff.rfl
    change (b = a ∧ i ∈ R U) ↔ (b = a ∧ f x i)
    refine and_congr_right fun e => ?_
    subst b
    have hm : i ∈ block a S := mem_block.mpr hi
    simpa [hm] using Finset.ext_iff.mp he i
  refine ⟨S ∩ (a.disjSum ∅),inter_subset_left,?_,?_⟩
  · refine (card_le_card inter_subset_right).trans ?_
    simpa using card_le_univ a
  rw [read_shared R S a,inter_left_idem]
  ext i
  rw [mem_inter,mem_inter,mem_row]
  refine and_congr_right (fun hi => ?_)
  rcases i with j | ⟨b,i⟩
  · simp [bit]
  change _ ↔ b = a ∧ f x i
  exact iff_of_false (by simp) (fun h => hn ⟨i,mem_inter.mpr
    ⟨mem_block.mpr (h.1 ▸ hi),mem_row.mpr h.2⟩⟩)

end Quadratic.Copies

end
