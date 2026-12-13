import Quadratic.Geometry.Core

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic

variable {n : ℕ}

theorem depth_big (hn : 4 ≤ n) : n * 44 ≤ depth n := by
  calc
    _ ≤ n * n ^ 3 := Nat.mul_le_mul_left _ (by
      exact le_trans (by decide : 44 ≤ 4 ^ 3) (Nat.pow_le_pow_left hn 3))
    _ = depth n := by unfold depth; ring

theorem small_power (hn : 4 ≤ n) : depth n * copies n + 1 ≤ 2 ^ depth n := by
  change depth n * copies n < 2 ^ depth n
  calc
    _ = n ^ 44 := by unfold copies depth; ring
    _ < (2 ^ n) ^ 44 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
    _ = 2 ^ (n * 44) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (depth_big hn)

theorem sizes (hn : 4 ≤ n) :
    depth n * copies n + 1 < 2 ^ (depth n)^2 ∧
    Fintype.card (Rec (depth n) (copies n)) ≤ 2 ^ (depth n)^2 := by
  have hk : 1 < depth n := by have := depth_big hn;omega
  have hm := small_power hn
  constructor
  · apply hm.trans_lt
    apply Nat.pow_lt_pow_right (by decide)
    rw [sq]
    simpa using Nat.mul_lt_mul_of_pos_left hk (by omega : 0 < depth n)
  unfold Rec
  rw [Fintype.card_fun,Fintype.card_option,Fintype.card_fin,Fintype.card_fin,sq,pow_mul]
  have h := Nat.le_mul_of_pos_left (copies n) (by omega : 0 < depth n)
  exact Nat.pow_le_pow_left (by omega) _

theorem Rule.exists_core {A : ℕ} (hn : 4 ≤ n)
    (hs : ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 2^((depth n)^2) →
      ∃ R : Rule (depth n) (copies n) F, R.Short A) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Nonempty X) (f : X → X → Prop),
      Sharp f (depth n + 1) ∧ MutualTests.Unlabeled (family f) (cost A) := by
  let F := GaloisField 2 ((depth n)^2)
  let : Fintype F := Fintype.ofFinite F
  have hne : 0 < n := by omega
  have hf : Fintype.card F = 2 ^ (depth n)^2 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ (by unfold depth;positivity)]
  let : NeZero (copies n) := ⟨by unfold copies depth;positivity⟩
  obtain ⟨R,hr⟩ := hs F hf
  obtain ⟨hl,hc⟩ := sizes hn
  exact Rule.core hr (Function.Embedding.nonempty_of_card_le (hc.trans hf.ge)).some (hl.trans_eq hf.symm)

end Quadratic

end
