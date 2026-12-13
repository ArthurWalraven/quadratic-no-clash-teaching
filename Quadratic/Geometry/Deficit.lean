import Quadratic.Geometry.Turns
import Quadratic.Geometry.Quota

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic.Stage

open Quadratic.Hamming

variable {k m h : ℕ} {F X : Type} {R : Rule k m F} {s t : Name k F} {w z P Q : Rec k m}
variable (d : Stage R h X) {r x y : X} {v u p : Child X m F} {a b : Dir X m}

variable [Field F] (A : Turns k m F X)

def Free (r : X) (U : Finset X) (t : Move k m) :=
  ∀ c : F, ∀ x ∈ U, d.bit (A.go t r c) x ↔ d.bit r x

def Forcing := ∀ r U, ¬ d.Full r U → ∃ t, Available h t ∧ d.Free A r U t

theorem forcing_base : (base R).Forcing (Turns.base k m F) := by
  intro r U hn
  have he : U = ∅ := by
    by_contra ht
    have hc := card_pos.mpr (nonempty_iff_ne_empty.mpr ht)
    apply hn
    intro j hj
    by_cases hz : j = 0
    · omega
    simpa [base,show j = 1 by omega] using (show 1 ≤ #U from hc)
  exact ⟨none,by intro i g h;contradiction,fun _ _ h => (by simp [he] at h)⟩

variable [Fintype X] (code : Rec k m ↪ F)

def slice (v : Child X m F) (S : Finset (Lift X m F)) :=
  univ.filter fun x => (v,x) ∈ S

omit [Field F] in
@[simp] theorem mem_slice {S : Finset (Lift X m F)} :
    x ∈ slice v S ↔ (v,x) ∈ S := by simp [slice]

theorem center_only (hh : h < k) {S : Finset (Lift X m F)}
    (hn : ¬ (d.bump code hh).Full (v,r) S) (hf : d.Full r (slice v S)) :
    #(slice v S) ≤ h+1 ∧ S = (slice v S).image (Prod.mk v) := by
  unfold Full at hn
  push Not at hn
  obtain ⟨j,hj,hbad⟩ := hn
  have hbig : h+1 < j := by
    by_contra! hsmall
    apply hbad.not_ge
    apply (hf j hsmall).trans
    refine card_le_card_of_injOn (Prod.mk v) ?_ (fun _ _ _ _ he => (Prod.mk.inj he).2)
    intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_slice.mp hx,by simpa [bump,nextDepart] using hd⟩
  rw [filter_true_of_mem (by intro x _;exact ((d.bump code hh).levels _ _).trans_lt hbig)] at hbad
  have hs : (slice v S).image (Prod.mk v) ⊆ S := image_subset_iff.mpr fun _ h => mem_slice.mp h
  have he : #((slice v S).image (Prod.mk v)) = #(slice v S) :=
    card_image_of_injective _ fun _ _ he => (Prod.mk.inj he).2
  have hv := hf (h+1) le_rfl
  have := hv.trans (card_filter_le _ _)
  have := card_le_card hs
  exact ⟨by omega,(eq_of_subset_of_card_le hs (by omega)).symm⟩

theorem forcing_bump (hh : h < k) (ha : d.Forcing A) :
    (d.bump code hh).Forcing (A.bump h) := by
  rintro ⟨v,r⟩ S hn
  by_cases hf : d.Full r (slice v S)
  · obtain ⟨hl,he⟩ := d.center_only code hh hn hf
    obtain ⟨g,hg⟩ := d.extends_all hh hf hl
    let t : Move k m := some (⟨h,hh⟩,g)
    have ht : Available (h+1) t := by
      intro i f hi
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hi)
      exact Nat.lt_succ_self h
    refine ⟨t,ht,fun c x hx => ?_⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (he ▸ hx)
    unfold t
    rw [A.top hh]
    change d.next (shift (r,g) v c,r) (v,y) ≠ none ↔ d.next (v,r) (v,y) ≠ none
    by_cases hc : c = 0
    · rw [hc,shift_zero]
    rw [d.on_edge (shift_spoke _ _ hc).symm,data]
    exact hg _ hy
  obtain ⟨t,ht,he⟩ := ha r (slice v S) hf
  refine ⟨t,ht.lift,?_⟩
  rintro c ⟨u,x⟩ hx
  rw [A.lower ht]
  change d.next (v,A.go t r c) (u,x) ≠ none ↔ d.next (v,r) (u,x) ≠ none
  by_cases hv : v = u
  · subst u
    rw [data,data]
    exact he c x (mem_slice.mpr hx)
  rw [d.outside hv,d.outside hv]

end Quadratic.Stage

end
