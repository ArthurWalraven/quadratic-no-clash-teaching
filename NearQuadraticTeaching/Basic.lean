import Mathlib

/-!
# Teaching sets and teaching dimension

Concept classes are finite set families `𝒞 : Finset (Finset α)`; a concept `x ⊆ α` is the set of
coordinates where the corresponding binary row equals one.  The VC dimension is Mathlib's
`Finset.vcDim`.
-/

open Finset

namespace NQT

variable {α : Type*} [DecidableEq α]

/-- `S` is a teaching set for the concept `x` in the class `𝒞`: the only concept of `𝒞` that
agrees with `x` on `S` is `x` itself. -/
def IsTeachingSet (𝒞 : Finset (Finset α)) (x S : Finset α) : Prop :=
  ∀ y ∈ 𝒞, y ∩ S = x ∩ S → y = x

/-- The teaching dimension `TD(x, 𝒞)`: the least size of a teaching set for `x` in `𝒞`. -/
noncomputable def teachingDim (𝒞 : Finset (Finset α)) (x : Finset α) : ℕ :=
  sInf {n | ∃ S : Finset α, IsTeachingSet 𝒞 x S ∧ S.card = n}

theorem teachingDim_le {𝒞 : Finset (Finset α)} {x S : Finset α} (hS : IsTeachingSet 𝒞 x S) :
    teachingDim 𝒞 x ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

theorem le_teachingDim {𝒞 : Finset (Finset α)} {x : Finset α} {n : ℕ}
    (hex : ∃ S, IsTeachingSet 𝒞 x S)
    (h : ∀ S, IsTeachingSet 𝒞 x S → n ≤ S.card) : n ≤ teachingDim 𝒞 x := by
  obtain ⟨S, hS⟩ := hex
  have hne : {n | ∃ S : Finset α, IsTeachingSet 𝒞 x S ∧ S.card = n}.Nonempty := ⟨_, S, hS, rfl⟩
  obtain ⟨S', hS', hc⟩ := Nat.sInf_mem hne
  unfold teachingDim
  rw [← hc]
  exact h S' hS'

theorem teachingDim_eq {𝒞 : Finset (Finset α)} {x : Finset α} {n : ℕ}
    (hex : ∃ S, IsTeachingSet 𝒞 x S ∧ S.card ≤ n)
    (h : ∀ S, IsTeachingSet 𝒞 x S → n ≤ S.card) : teachingDim 𝒞 x = n := by
  obtain ⟨S, hS, hc⟩ := hex
  exact le_antisymm ((teachingDim_le hS).trans hc) (le_teachingDim ⟨S, hS⟩ h)

end NQT
