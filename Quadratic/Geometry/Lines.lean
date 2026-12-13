import Quadratic.Interface

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic.Hamming

variable {I F : Type} {v u w : I → F} {i j : I}

def Along (i : I) (v u : I → F) := ∀ j, j ≠ i → v j = u j

def Near (v u : I → F) := v = u ∨ ∃ i, Along i v u

def Spoke (i : I) (v u : I → F) := v ≠ u ∧ Along i v u

def side (v u : I → F) := if h : ∃ i, Spoke i v u then some h.choose else none

theorem Along.refl (i : I) (v : I → F) : Along i v v := fun _ _ => rfl

theorem Along.symm (h : Along i v u) : Along i u v := fun j hj => (h j hj).symm

theorem Along.trans (h : Along i v u) (h' : Along i u w) : Along i v w :=
  fun j hj => (h j hj).trans (h' j hj)

theorem Spoke.ne (h : Spoke i v u) : v i ≠ u i := by
  intro hi
  apply h.1
  funext j
  by_cases hj : j = i
  · exact hj ▸ hi
  exact h.2 _ hj

theorem Spoke.unique (h : Spoke i v u) (h' : Spoke j v u) : i = j :=
  by_contra fun hn => h.ne (h'.2 _ hn)

theorem Spoke.symm (h : Spoke i v u) : Spoke i u v := ⟨h.1.symm,h.2.symm⟩

theorem Spoke.near (h : Spoke i v u) : Near v u := .inr ⟨_,h.2⟩

theorem side_iff : side v u = some i ↔ Spoke i v u := by
  unfold side
  split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec,h.choose_spec.unique⟩
  exact iff_of_false (by simp) (fun hh => h ⟨i,hh⟩)

theorem Near.symm (h : Near v u) : Near u v :=
  h.imp Eq.symm fun ⟨i,hi⟩ => ⟨i,hi.symm⟩

theorem Near.forced (h : Near v u) (hi : v i ≠ u i) : Along i v u := by
  obtain h|⟨j,hj⟩ := h
  · exact (hi (congrFun h i)).elim
  by_cases he : i = j
  · exact he.symm ▸ hj
  exact (hi (hj _ he)).elim

theorem through (hc : Spoke i u w) (hu : Near v u) (hw : Near v w) : Along i v u := by
  by_cases he : v i = u i
  · exact (hw.forced (he ▸ hc.ne)).trans hc.2.symm
  exact hu.forced he

def corner (u w : I → F) (flip : Bool) :=
  if h : ∃ i, u i ≠ w i then
    if flip then Function.update u h.choose (w h.choose) else Function.update w h.choose (u h.choose)
  else u

theorem eq_update (h : Along i v u) (he : v i = w i) :
    v = Function.update u i (w i) := by
  funext j
  by_cases hj : j = i
  · subst j
    simpa only [Function.update_self]
  exact (h j hj).trans (Function.update_of_ne hj _ _).symm

theorem two_centers (h : ¬Near u w) (hu : Near v u) (hw : Near v w) :
    ∃ b, v = corner u w b := by
  have hn : ∃ i, u i ≠ w i := by
    by_contra! h'
    exact h (.inl (funext h'))
  let i := hn.choose
  have hh : u i ≠ w i := hn.choose_spec
  by_cases he : v i = w i
  · have hs := hu.forced (show v i ≠ u i from fun h' => hh (h'.symm.trans he))
    exact ⟨true,by rw [corner,dif_pos hn];exact eq_update hs he⟩
  have h₁ := hw.forced he
  have h₂ : v i = u i := by
    by_contra hn
    exact h (.inr ⟨i,(hu.forced hn).symm.trans h₁⟩)
  exact ⟨false,by rw [corner,dif_pos hn];exact eq_update h₁ h₂⟩

end Quadratic.Hamming

end
