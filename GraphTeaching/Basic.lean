import MutualTests.Stable

/-!
# Teaching parameters for finite binary classes

The rows and samples are sets of positive sites. A sample is given by its
domain and its positive subset. The no-clash and full-row stability predicates
are `MutualTests.NonClashing` and `MutualTests.StableOnFull`.
-/

open Finset NQT

namespace GraphTeaching

variable {α : Type*} [DecidableEq α]

/-- Minimum individual teaching dimension, with value zero on the empty class. -/
noncomputable def t (C : Finset (Finset α)) : ℕ :=
  sInf {n | ∃ x ∈ C, teachingDim C x = n}

/-- Maximum individual teaching dimension. -/
noncomputable def td (C : Finset (Finset α)) : ℕ :=
  C.sup (teachingDim C)

/-- Maximum of the minimum teaching dimension over all subclasses. -/
noncomputable def rtd (C : Finset (Finset α)) : ℕ :=
  C.powerset.sup t

variable {B C : Finset (Finset α)} {x : Finset α}

@[simp] theorem t_empty : t (∅ : Finset (Finset α)) = 0 := by
  simp [t]

theorem t_le (hx : x ∈ C) : t C ≤ teachingDim C x := Nat.sInf_le ⟨x, hx, rfl⟩

theorem exists_t (h : C.Nonempty) : ∃ x ∈ C, teachingDim C x = t C := by
  obtain ⟨x, hx⟩ := h
  exact Nat.sInf_mem (s := {n | ∃ y ∈ C, teachingDim C y = n}) ⟨_, x, hx, rfl⟩

theorem le_td (hx : x ∈ C) : teachingDim C x ≤ td C := le_sup (f := teachingDim C) hx

theorem le_rtd (h : B ⊆ C) : t B ≤ rtd C := le_sup (f := t) (mem_powerset.2 h)

end GraphTeaching
