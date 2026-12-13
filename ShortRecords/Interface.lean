import Mathlib

/-!
# The two finite ingredients of the short-record construction
-/

open Finset Filter
open scoped Classical

noncomputable section

namespace ShortRecords

def levels (q : ℕ) := q ^ 2
def versions (q : ℕ) := (levels q) ^ 5
def colors (q : ℕ) := (levels q) ^ 10
def scale (q : ℕ) := Nat.clog 2 q
def unitLog (q : ℕ) := 2 * scale q
def win (q : ℕ) := (unitLog q) ^ 2
def dim (q : ℕ) := Nat.clog 2 (unitLog q)

abbrev Cube (K : Type) (r : ℕ) := K × (Fin r → K)

variable {q k m R r u L : ℕ} {K : Type} [Field K]

def cube (a : Cube K r) : Finset K :=
  univ.image fun T : Finset (Fin r) => a.1 + ∑ i ∈ T, a.2 i

abbrev Test (R m : ℕ) := Fin R → Fin m → ℕ → Prop

structure GoodTables (q k m R r C : ℕ) (K : Type) [Field K]
    (pass : Test R m) (F : Fin m → Cube K r) : Prop where
  width : ∀ g, #(cube (F g)) = 2^r
  quota : ∀ S : Finset (Fin R × ℕ × K), (∀ x ∈ S, x.2.1 ≤ q) →
    (∀ t : ℕ, #(S.filter fun x => x.2.1 ≤ t) ≤ t) →
    ∃ g, ∀ x ∈ S, pass x.1 g x.2.1 ∧ x.2.2 ∉ cube (F g)
  density : ∀ g s, 0 < s → s ≤ q →
    (↑(#(univ.filter fun c => pass c g s)) : ℝ) ≤
      R * Real.exp (-(Real.log k / (C * Real.sqrt (q * (s : ℝ)))))
  passCount : ∀ (J : Type) [Fintype J] (c : J → Fin R) (t : J → ℕ),
    #(univ.image fun hg : Fin k × Fin m =>
      fun i : J => decide (pass (c i) hg.2 (hg.1.val + 1 - t i))) ≤
        (Fintype.card J + 1)^C
  cubeCount : ∀ (J : Type) [Fintype J] (y : J → K),
    #(univ.image fun g : Fin m => fun i : J => decide (y i ∈ cube (F g))) ≤
      (Fintype.card J + 1)^C

def TableGoal : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ᶠ q : ℕ in atTop,
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K 2),
      Fintype.card K = 128 * 2^(scale q) ∧
      ∃ (pass : Test (colors q) (versions q)) (F : Fin (versions q) → Cube K (dim q)),
        GoodTables q (levels q) (versions q) (colors q) (dim q) C K pass F

abbrev Slot (k m : ℕ) := Option (Fin k × Fin m)
abbrev History (k m L : ℕ) := Fin L → Slot k m
abbrev Oracle (Γ K : Type) (k m L : ℕ) := Γ → Fin L → History k m L → K

def second [NeZero m] (G : Fin L → Option (Fin m)) (z : History k m L) (j : Fin L) :=
  (G j).getD (((z j).map Prod.snd).getD 0)

def survives {Γ : Type} [NeZero m] (F : Fin m → Cube K r)
    (P : Oracle Γ K k m L) (I : Finset Γ) (M : Finset (Fin L))
    (G : Fin L → Option (Fin m)) (z : History k m L) : Prop :=
  (∀ j, j ∉ M → z j = none) ∧ ∀ γ ∈ I, ∀ j ∈ M, P γ j z ∉ cube (F (second G z j))

def eligible {Γ : Type} (F : Fin m → Cube K r) (P : Oracle Γ K k m L)
    (γ : Γ) (M : Finset (Fin L)) (source : Fin L → Option (Slot k m))
    (zg : History k m L × (Fin L → Fin m)) : Prop :=
  ∀ j ∈ M, P γ j (fun b => (source b).getD (zg.1 b)) ∉ cube (F (zg.2 j))

structure GoodOracle (q u C₁ C₂ : ℕ) {Γ : Type} [NeZero m] (F : Fin m → Cube K r)
    (P : Oracle Γ K k m L) : Prop where
  past : ∀ γ j z z', (∀ b < j, z b = z' b) → P γ j z = P γ j z'
  survival : ∀ (I : Finset Γ), #I = C₁ * q →
    ∀ (M : Finset (Fin L)) (G : Fin L → Option (Fin m)),
      #(univ.filter (survives F P I M G)) ≤ 2^(C₂*L)
  count : ∀ (J : Type) [Fintype J] (γ : J → Γ) (M : J → Finset (Fin L))
      (source : J → Fin L → Option (Slot k m)),
    #(univ.image fun zg : History k m L × (Fin L → Fin m) =>
      fun i : J => decide (eligible F P (γ i) (M i) (source i) zg)) ≤
        (1 + Fintype.card J * (u+1)^6)^(16*L*(r+1))

def PolynomialGoal : Prop :=
  ∃ C₁ C₂ : ℕ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ q : ℕ in atTop,
    ∀ [NeZero (versions q)] (Γ K : Type) [Fintype Γ] [Field K] [Fintype K] [CharP K 2],
      Fintype.card Γ ≤ (levels q)^(12*levels q) →
      Fintype.card K = 128 * 2^(scale q) →
      ∀ (F : Fin (versions q) → Cube K (dim q)), (∀ g, #(cube (F g)) = 2^(dim q)) →
      ∃ P : Oracle Γ K (levels q) (versions q) (win q),
        GoodOracle q (unitLog q) C₁ C₂ F P

end ShortRecords
