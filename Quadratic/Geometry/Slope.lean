import Quadratic.Geometry.Lines

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic.Hamming

variable {I F : Type} {v u w : I → F} {i j : I}

variable [Field F] [Fintype I]

def amount (v : I → F) := ∑ i, v i

def weighted (a v : I → F) := ∑ i, v i * a i

theorem Along.diff (h : Along i v u) : amount v - amount u = v i - u i := by
  rw [amount,amount,← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ _)]
  exact fun j _ hj => sub_eq_zero.mpr (h _ hj)

theorem Spoke.amount (h : Spoke i v u) : amount v ≠ amount u :=
  sub_ne_zero.mp (h.2.diff ▸ sub_ne_zero.mpr h.ne)

theorem Along.slope (h : Along i v u) (a : I → F) :
    weighted a v - weighted a u = (amount v - amount u) * a i := by
  rw [h.diff,sub_mul,weighted,weighted,← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ _)]
  intro j _ hj
  rw [h _ hj,sub_self]

theorem same_weight (hu : Spoke i v u) (hw : Spoke j v w)
    (a : I → F) (hp : amount u = amount w) (hc : weighted a u = weighted a w) :
    a i = a j := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hu.amount)
  rw [← hu.2.slope,hp,hc,hw.2.slope]

omit [Fintype I]

def shift (i : I) (v : I → F) (t : F) := Function.update v i (v i+t)

@[simp] theorem shift_zero (i : I) (v : I → F) : shift i v 0 = v := by simp [shift]

@[simp] theorem shift_add (i : I) (v : I → F) (t s : F) :
    shift i (shift i v t) s = shift i v (t+s) := by simp [shift,add_assoc]

theorem shift_injective (i : I) (v : I → F) : Function.Injective (shift i v) := by
  intro t s h
  simpa [shift] using congrFun h i

theorem shift_along (i : I) (v : I → F) (t : F) : Along i v (shift i v t) :=
  fun _ hj => (Function.update_of_ne hj _ _).symm

theorem shift_spoke (i : I) (v : I → F) {t : F} (h : t ≠ 0) : Spoke i v (shift i v t) :=
  ⟨fun he => h (shift_injective i v (he.symm.trans (shift_zero i v).symm)),shift_along _ _ _⟩

end Quadratic.Hamming

end
