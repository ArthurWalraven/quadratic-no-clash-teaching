import Quadratic.OffsetProof.Extremes

/-!
# Hitting tests for one unknown letter per block
-/

open Finset
open scoped Classical

noncomputable section

namespace Quadratic.OffsetProof

structure Problem (q k m L : ℕ) (I K : Type) where
  D : Masks q k m K
  T : Finset (Fin q)
  g : Fin q → Fin m
  J : Finset (Fin q)
  b : I → Fin q
  e : I → Fin L
  f : I → K × K

abbrev Letters (q k m : ℕ) := Fin q → Letter k m

namespace Problem

variable {q k m L : ℕ} {I K : Type} [Field K]
variable (Q : Problem q k m L I K)

def key (i : I) := (Q.b i, Q.f i)

def offset (i : I) := (Q.e i).val

def color (x : Letters q k m) (i : I) := affine (Q.f i) (Q.D.code (Q.b i) (x (Q.b i)))

def hit (x : Letters q k m) (i : I) :=
  OffsetHit Q.D Q.T Q.g (Q.b i) (Q.e i) (Q.color x i)

def answer (x : Letters q k m) (i : I) :=
  decide (Q.b i ∈ Q.J ∧ Q.hit x i)

theorem miss_convex (x : Letters q k m) (i j l : I)
    (hj : Q.key j = Q.key i) (hl : Q.key l = Q.key i)
    (hji : Q.offset j ≤ Q.offset i) (hil : Q.offset i ≤ Q.offset l)
    (nj : ¬Q.hit x j) (nl : ¬Q.hit x l) : ¬Q.hit x i := by
  obtain ⟨hb,hf⟩ := Prod.mk.inj hj
  obtain ⟨hc,he⟩ := Prod.mk.inj hl
  rintro ⟨c,ht,hbc,hlo,hhi,hh⟩
  unfold offset at hji hil
  by_cases hm : L ≤ 1 + ahead Q.T (Q.b i) c
  · apply nj
    unfold hit color
    rw [hb,hf]
    exact ⟨c,ht,hbc,by omega,by omega,hh⟩
  apply nl
  unfold hit color
  rw [hc,he]
  exact ⟨c,ht,hbc,by omega,by omega,hh⟩

theorem same_hit {x y : Letters q k m} {i : I}
    (h : x (Q.b i) = y (Q.b i) ∨ (Q.f i).1 = 0) :
    Q.hit x i ↔ Q.hit y i := by
  unfold hit color
  rcases h with h | h
  · rw [h]
  simp [affine,h]

end Problem

end Quadratic.OffsetProof

end
