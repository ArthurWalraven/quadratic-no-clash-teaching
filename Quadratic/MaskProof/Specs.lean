import Quadratic.MaskProof.Sampling

/-!
# A finite union over all possible witnesses to failure of sparsity

Store the versions as pairs and the maps as triples. In particular nothing
requires choosing a family of affine maps before the draw.
-/

open Finset ShortRecords.Table
open scoped Classical

noncomputable section

namespace Quadratic.MaskProof

variable {X Y K : Type} {q k m B s M : ℕ}

theorem pr_sets [Fintype X] [DecidableEq X] [Fintype Y] (s : ℕ)
    (P : Finset X → Y → Prop) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ S, #S ≤ s → pr (P S) ≤ p) :
    pr (fun w => ∃ S, #S ≤ s ∧ P S w) ≤ ((Fintype.card X : ℝ) + 1)^s * p := by
  let D := univ.filter fun F : Finset X => #F ≤ s
  have he (S) : S ∈ D ↔ #S ≤ s := by simp [D]
  refine le_trans (pr_le (Q := fun w => ∃ S ∈ D, P S w) ?_) ?_
  · rintro w ⟨S,hs,hS⟩
    exact ⟨S,(he _).mpr hs,hS⟩
  refine (pr_exists_le D P fun S hs => h S ((he _).mp hs)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast NQT.card_filter_card_le (α := X) s) hp

abbrev MapEntry (q : ℕ) (K : Type) := Fin q × K × K
abbrev Draw (q k m : ℕ) (K : Type) := (Slot q k m → K) × Grid q m K

variable [Field K] [Fintype K]

def maps (E : Finset (MapEntry q K)) (i : Slot q k m) :=
  univ.filter fun f => (i.1,f) ∈ E

def SparseFail (B M s : ℕ) (w : Draw q k m K) : Prop :=
  ∃ U : Finset (Pair q m), #U ≤ M ∧
  ∃ E : Finset (MapEntry q K), #E ≤ M * B ∧
  ∃ S : Finset (Slot q k m), #S ≤ s ∧
    #S = s ∧ Valid B (maps E) S ∧ allHit U (maps E) S w

theorem sparse_pr [NeZero q] {ρ z : ℝ} (hl : M * rate q q ≤ ρ) (hr : ρ ≤ 1) (hz : 0 ≤ z)
    (hs : (B : ℝ)^2 * (s + 1) / Fintype.card K + ρ^B ≤ z) :
    pr (SparseFail (q := q) (k := k) (m := m) (K := K) B M s) ≤
      ((Fintype.card (Pair q m) : ℝ) + 1)^M *
        (((Fintype.card (MapEntry q K) : ℝ) + 1)^(M*B) *
          (((Fintype.card (Slot q k m) : ℝ) + 1)^s * z^s)) := by
  unfold SparseFail
  refine pr_sets M (fun U w => ∃ E : Finset (MapEntry q K), #E ≤ M * B ∧
    ∃ S : Finset (Slot q k m), #S ≤ s ∧
      #S = s ∧ Valid B (maps E) S ∧ allHit U (maps E) S w) (by positivity) ?_
  intro U hu
  refine pr_sets (M * B) (fun E w => ∃ S : Finset (Slot q k m), #S ≤ s ∧
    #S = s ∧ Valid B (maps E) S ∧ allHit U (maps E) S w) (by positivity) ?_
  intro E _
  refine pr_sets s (fun S w =>
    #S = s ∧ Valid B (maps E) S ∧ allHit U (maps E) S w) (by positivity) ?_
  intro S hS
  by_cases hv : #S = s ∧ Valid B (maps E) S
  · have hh := allHit_pr hu hv.2 hS hl hr
    rw [hv.1] at hh
    refine le_trans (pr_le fun _ h => h.2.2) (hh.trans ?_)
    have hρ : 0 ≤ ρ := le_trans (mul_nonneg (by positivity) (rate_nonneg q q)) hl
    exact pow_le_pow_left₀ (by positivity) hs _
  have hn : ∀ w : Draw q k m K, ¬(#S = s ∧ Valid B (maps E) S ∧ allHit U (maps E) S w) :=
    fun _ h => hv ⟨h.1,h.2.1⟩
  rw [pr_card, filter_false_of_mem (fun w _ => hn w)]
  simp [pow_nonneg hz]

end Quadratic.MaskProof

end
