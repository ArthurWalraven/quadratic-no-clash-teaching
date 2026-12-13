import Quadratic.Geometry.Step

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic.Stage

open Quadratic.Hamming

variable {k m h : ℕ} {F X : Type} {R : Rule k m F} {s t : Name k F} {w z P Q : Rec k m}
variable (d : Stage R h X) {r x y : X} {v u p : Child X m F} {a b : Dir X m}

def Positive := ∀ r : X, ∃ U : Finset X, #U = h+1 ∧ (∀ x ∈ U, d.bit r x) ∧
  ∀ s, (∀ x ∈ U, d.bit s x) → s = r

theorem positive_base [Field F] : (base R).Positive := by
  intro r
  exact ⟨{r},card_singleton _,fun i hi => (base_bit _ _ _).mpr (mem_singleton.mp hi).symm,
    fun s hs => (base_bit _ _ _).mp (hs _ (mem_singleton_self _))⟩

theorem on_edge_bit {r : X} (ha : Spoke a v u) (hx : d.next (v,r) (u,x) ≠ none) :
    d.bit a.1 x := by
  rw [d.on_edge ha] at hx
  intro he
  rw [copy,he] at hx
  exact hx rfl

variable [Field F] [Fintype X] (code : Rec k m ↪ F)

theorem positive_bump [NeZero m] [Nontrivial X] (hh : h < k) (hp : d.Positive) :
    (d.bump code hh).Positive := by
  rintro ⟨v,y⟩
  obtain ⟨x,hx⟩ := exists_ne y
  let a : Dir X m := (x,0)
  let u := shift a v 1
  have ha : Spoke a v u := shift_spoke _ _ one_ne_zero
  obtain ⟨z,hz⟩ := d.copy_seed hh a
  obtain ⟨U,hU,hu,ht⟩ := hp y
  let W := U.image (Prod.mk v)
  have he : (u,z) ∉ W := by
    rintro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    exact ha.1 (Prod.mk.inj hi).1
  refine ⟨insert (u,z) W,?_,?_,?_⟩
  · rw [card_insert_of_notMem he]
    unfold W
    rw [card_image_of_injective _ (fun i j h => (Prod.mk.inj h).2),hU]
  · intro i hi
    change d.next (v,y) i ≠ none
    rcases mem_insert.mp hi with rfl|hw
    · rwa [d.on_edge ha]
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
    rw [data]
    exact hu j hj
  rintro ⟨p,r⟩ hs
  have hm (i) (hi : i ∈ U) : d.next (p,r) (v,i) ≠ none :=
    hs _ (mem_insert_of_mem (mem_image_of_mem _ hi))
  by_cases hv : p = v
  · subst p
    have hr : r = y := ht r (fun i hi => by
      have hh := hm i hi
      rw [data] at hh
      exact hh)
    exact Prod.ext rfl hr
  obtain ⟨i,hi⟩ := card_pos.mp (hU.symm ▸ Nat.succ_pos _ : 0 < #U)
  have hn := d.near_of_next (hm i hi)
  have hn' := d.near_of_next (show d.next (p,r) (u,z) ≠ none from
    hs _ (mem_insert_self _ _))
  have hl : Spoke a p v := ⟨hv,through ha hn hn'⟩
  exact (hx (ht x (fun j hj => d.on_edge_bit hl (hm j hj)))).elim

end Quadratic.Stage

end
