import Quadratic.Geometry.Atlas
import Quadratic.Geometry.Active
import MutualTests.Messages

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic

open MutualTests (Menu)

variable {X Y : Type} [Fintype Y]

def row (f : X → Y → Prop) (r : X) := univ.filter (f r)

@[simp] theorem mem_row {f : X → Y → Prop} {r : X} {x : Y} :
    x ∈ row f r ↔ f r x := by simp [row]

variable [Fintype X] [DecidableEq Y]

def family (f : X → Y → Prop) := univ.image (row f)

@[simp] theorem mem_family {f : X → Y → Prop} {z : Finset Y} :
    z ∈ family f ↔ ∃ r, row f r = z := by simp [family]

theorem row_mem (f : X → Y → Prop) (r : X) : row f r ∈ family f :=
  mem_family.mpr ⟨r,rfl⟩

namespace Cue

def keys (U : Finset Y) := U ×ˢ (U ×ˢ (U ×ˢ ((univ : Finset Bool) ×ˢ U.powerset)))

omit [Fintype Y] [DecidableEq Y] in
theorem keys_card {K : ℕ} (U : Finset Y) (hu : #U ≤ K) :
    #(keys U) ≤ 2 ^ (4 * K + 1) := by
  have hc : #U ≤ 2 ^ K := hu.trans Nat.lt_two_pow_self.le
  simp only [keys,card_product,card_univ,Fintype.card_bool,card_powerset]
  refine (Nat.mul_le_mul hc (Nat.mul_le_mul hc (Nat.mul_le_mul hc
    (Nat.mul_le_mul (le_refl 2) (Nat.pow_le_pow_right (by decide : 2 > 0) hu))))).trans ?_
  rw [← pow_succ',← pow_add,← pow_add,← pow_add,show K+(K+(K+(K+1))) = 4*K+1 by omega]

theorem select {A b : ℕ} {f : X → Y → Prop}
    (D : Cue Y → Finset Y → Finset (Y → Bool))
    (hD : ∀ c U, #(D c U) ≤ 2 ^ b)
    (hs : ∀ (r : X) (S : Finset Y), (∃ i ∈ S, f r i) →
      ∃ c : Cue Y, c.In S ∧ ∃ V ⊆ S, #V ≤ A ∧ ∃ y ∈ D c V,
        ∀ x ∈ S, y x = true ↔ f r x) :
    Menu (family f) (A + 3) (4 * (A + 3) + 1 + b + 1) := by
  let options (p : Y × Y × Y × Bool × Finset Y) :=
    (D ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1⟩ p.2.2.2.2).image fun y => univ.filter fun i => y i = true
  let decode (U : Finset Y) :=
    if #U ≤ A+3 then insert ∅ ((keys U).biUnion options) else ∅
  refine ⟨decode,?_,?_⟩
  · intro U
    by_cases hu : #U ≤ A+3
    · have hopt : ∀ p ∈ keys U, #(options p) ≤ 2 ^ b :=
        fun _ _ => card_image_le.trans (hD _ _)
      have hk : #((keys U).biUnion options) ≤ 2 ^ (4 * (A+3) + 1 + b) := by
        refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ hopt).trans ?_)
        rw [smul_eq_mul,pow_add]
        exact Nat.mul_le_mul_right _ (keys_card U hu)
      rw [show decode U = _ from if_pos hu]
      refine (card_insert_le _ _).trans ?_
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := 4 * (A+3)+1+b)
      omega
    · simp [decode,hu]
  intro S x hx
  obtain ⟨r,rfl⟩ := mem_family.mp hx
  rcases (S ∩ row f r).eq_empty_or_nonempty with hem | ⟨i,hi⟩
  · exact ⟨∅,empty_subset _,by simp,∅,by simp [decode],by simp [hem]⟩
  obtain ⟨⟨a,b,z,t⟩,⟨ha,hb,hz⟩,V,hv,hc,y,hy,he⟩ :=
    hs r S ⟨i,(mem_inter.mp hi).1,mem_row.mp (mem_inter.mp hi).2⟩
  let U := insert a (insert b (insert z V))
  have hu : U ⊆ S := insert_subset_iff.mpr ⟨ha,insert_subset_iff.mpr
    ⟨hb,insert_subset_iff.mpr ⟨hz,hv⟩⟩⟩
  have hsize : #U ≤ A+3 := by
    have := card_insert_le a (insert b (insert z V))
    have := card_insert_le b (insert z V)
    have := card_insert_le z V
    unfold U
    omega
  have hkey : (a,b,z,t,V) ∈ keys U := by
    simp only [keys,mem_product,mem_powerset]
    exact ⟨mem_insert_self ..,mem_insert_of_mem (mem_insert_self ..),
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_self ..)),mem_univ _,
      fun _ h => mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h))⟩
  refine ⟨U,hu,hsize,univ.filter (fun i => y i = true),?_,?_⟩
  · rw [show decode U = _ from if_pos hsize]
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨_,hkey,mem_image.mpr ⟨y,hy,rfl⟩⟩)
  ext i
  simp only [mem_inter,mem_filter,mem_univ,true_and,mem_row]
  exact and_congr_right (he i)

end Cue

end Quadratic

end
