import Quadratic.Geometry.Menu
import Quadratic.Geometry.Collision

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic

abbrev Owner (d : ℕ) := Finset (Fin d)

abbrev Site (d : ℕ) (Y : Type) := Fin d ⊕ (Owner d × Y)

namespace Copies

variable {X Y : Type} {d r : ℕ} {a b : Owner d} {f : X → Y → Prop}
  {x y : X} {i : Y} {S : Finset (Site d Y)}

def bit (d : ℕ) (f : X → Y → Prop) (u : Owner d × X) : Site d Y → Prop
  | .inl j => j ∈ u.1
  | .inr (b,i) => b = u.1 ∧ f u.2 i

def priv (a : Owner d) (i : Y) : Site d Y := .inr (a,i)

theorem inj (a : Owner d) : Function.Injective (priv (Y := Y) a) := by
  intro i j h
  exact (Prod.mk.inj (Sum.inr.inj h)).2

variable [Fintype Y]

def block (a : Owner d) (S : Finset (Site d Y)) := univ.filter fun i => priv a i ∈ S

@[simp] theorem mem_block : i ∈ block a S ↔ priv a i ∈ S := by simp [block]

theorem block_card (a : Owner d) (S : Finset (Site d Y)) : #(block a S) ≤ #S :=
  card_le_card_of_injOn (priv a) (fun _ h => mem_block.mp h) (inj a).injOn

theorem agree (h : Match f x y (block a S)) : Match (bit d f) (a,x) (a,y) S := by
  rintro (j | ⟨b,i⟩) hi
  · exact Iff.rfl
  change (b = a ∧ f x i) ↔ (b = a ∧ f y i)
  exact and_congr_right (fun he => h _ (mem_block.mpr (he ▸ hi)))

variable [DecidableEq Y]

theorem sharp (d : ℕ) (hr : 0 < r) (h : Sharp f r) : Sharp (bit d f) r := by
  constructor
  · rintro ⟨a,x⟩
    obtain ⟨U,hc,hp,ht⟩ := h.positive x
    refine ⟨U.image (priv a), (card_image_of_injective _ (inj a)).trans hc,?_,?_⟩
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact ⟨rfl,hp j hj⟩
    rintro ⟨b,y⟩ hy
    obtain ⟨i,hi⟩ := card_pos.mp (hr.trans_eq hc.symm)
    have he : a = b := (hy _ (mem_image_of_mem (priv a) hi)).1
    exact Prod.ext he.symm (ht _ fun _ hj => (hy _ (mem_image_of_mem (priv a) hj)).2)
  · rintro ⟨a,x⟩ S hs
    obtain ⟨y,hne,hy⟩ := h.rival x _ ((block_card a S).trans_lt hs)
    exact ⟨(a,y),fun he => hne (Prod.mk.inj he).2,agree hy⟩
  intro U hu
  let V (x : X) := block (∅ : Owner d) (U (∅,x))
  obtain ⟨x,y,hne,hx,hy⟩ := h.clash V (fun _ => (block_card _ _).trans_lt (hu _))
  exact ⟨(∅,x),(∅,y),fun he => hne (Prod.mk.inj he).2,agree hx,agree hy⟩

variable [Fintype X]

theorem shatter [Nonempty X] (d : ℕ) (f : X → Y → Prop) :
    d ≤ (family (bit d f)).vcDim := by
  let S := (univ : Finset (Fin d)).disjSum (∅ : Finset (Owner d × Y))
  have hs : (family (bit d f)).Shatters S := by
    intro W hw
    let x := Classical.arbitrary X
    refine ⟨row (bit d f) (W.toLeft,x),row_mem _ _,?_⟩
    ext i
    cases i with
    | inl j => simp [S,bit]
    | inr p =>
      have hn : Sum.inr p ∉ W := fun h => by simpa [S] using hw h
      simp [S,hn]
  simpa [S] using hs.card_le_vcDim

end Copies

end Quadratic

end
