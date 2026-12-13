import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A finite coloring lemma

A request specifies a set and one color required somewhere in it. There are fewer
than `2^r` requests, each on at least `q*r` points, where `q` is the palette size.
An integer count of bad colorings gives a simultaneous solution.
-/

open Finset

namespace UnlabeledCompression

private theorem miss_one_block {q : ℕ} (hq : 0 < q) :
    (q - 1) ^ q * 2 ≤ q ^ q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  simp only [Nat.succ_sub_one]
  by_cases hm : m = 0
  · simp [hm]
  have bernoulli (n : ℕ) : m ^ n * (m + n) ≤ (m + 1) ^ n * m := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        m ^ (n + 1) * (m + (n + 1))
            ≤ m ^ n * (m + n) * (m + 1) := by
              rw [pow_succ, mul_assoc, mul_assoc]
              exact Nat.mul_le_mul_left _ (by nlinarith)
        _ ≤ (m + 1) ^ n * m * (m + 1) := Nat.mul_le_mul_right _ ih
        _ = (m + 1) ^ (n + 1) * m := by ring
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hm)
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ (by omega)).trans (bernoulli (m + 1))

private theorem miss_many_blocks {q r x y : ℕ} (hq : 0 < q) (hx : q * r ≤ x) :
    (q - 1) ^ x * q ^ y * 2 ^ r ≤ q ^ (x + y) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx
  calc
    (q - 1) ^ (q * r + d) * q ^ y * 2 ^ r
        = ((q - 1) ^ q * 2) ^ r * (q - 1) ^ d * q ^ y := by
            rw [pow_add, pow_mul, mul_pow]
            ring
    _ ≤ (q ^ q) ^ r * q ^ d * q ^ y :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left (miss_one_block hq) _)
        (Nat.pow_le_pow_left (Nat.sub_le ..) _))
    _ = q ^ (q * r + d + y) := by rw [pow_add, pow_add, pow_mul]

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

private def avoid (U : Finset A) (colors : Finset B) (p : Finset A × B) :
    Finset (↥U → B) :=
  Fintype.piFinset (fun a : ↥U => if a.val ∈ p.1 then colors.erase p.2 else colors)

private theorem card_avoid {r : ℕ} {U : Finset A} {colors : Finset B} {p : Finset A × B}
    (hc : p.2 ∈ colors) (hp : p.1 ⊆ U) (hsize : colors.card * r ≤ p.1.card) :
    (avoid U colors p).card * 2 ^ r ≤ colors.card ^ U.card := by
  let P := fun a : ↥U => a.val ∈ p.1
  have hx : p.1.card ≤ (univ.filter P).card := by
    refine le_trans (card_le_card ?_) (card_image_le (f := Subtype.val))
    intro a ha
    exact mem_image.mpr ⟨⟨a, hp ha⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩
  have ht := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ, Fintype.card_coe] at ht
  unfold avoid
  rw [Fintype.card_piFinset]
  simp only [apply_ite Finset.card, card_erase_of_mem hc]
  rw [Finset.prod_ite, prod_const, prod_const, ← ht]
  exact miss_many_blocks (card_pos.mpr ⟨_, hc⟩) (hsize.trans hx)

/-- There is a total coloring meeting every request. Only its values on the union of
the requested sets matter. -/
theorem exists_coloring (colors : Finset B) (hc : colors.Nonempty)
    (requests : Finset (Finset A × B)) {r : ℕ} (hcount : requests.card < 2 ^ r)
    (hsize : ∀ p ∈ requests, p.2 ∈ colors ∧ colors.card * r ≤ p.1.card) :
    ∃ f : A → B, ∀ p ∈ requests, ∃ a ∈ p.1, f a = p.2 := by
  let U := requests.biUnion Prod.fst
  let Ω : Finset (↥U → B) := Fintype.piFinset (fun _ => colors)
  let bad := requests.biUnion (avoid U colors)
  have hΩ : Ω.card = colors.card ^ U.card := by
    simp [Ω]
  have hU (p) (hp : p ∈ requests) : p.1 ⊆ U :=
    fun _ ha => mem_biUnion.mpr ⟨p, hp, ha⟩
  have hbad : bad.card * 2 ^ r ≤ requests.card * Ω.card := by
    calc
      bad.card * 2 ^ r ≤ (∑ p ∈ requests, (avoid U colors p).card) * 2 ^ r :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ p ∈ requests, (avoid U colors p).card * 2 ^ r := sum_mul ..
      _ ≤ ∑ _p ∈ requests, Ω.card := by
        apply sum_le_sum
        intro p hp
        rw [hΩ]
        exact card_avoid (hsize p hp).1 (hU p hp) (hsize p hp).2
      _ = requests.card * Ω.card := by simp
  have hpos : 0 < Ω.card := hΩ.symm ▸ Nat.pow_pos (card_pos.mpr hc)
  have hlt : bad.card < Ω.card := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ r)
    exact lt_of_le_of_lt hbad (by rw [mul_comm Ω.card]; exact Nat.mul_lt_mul_of_pos_right hcount hpos)
  obtain ⟨f, hf, hgood⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨b₀, _⟩ := hc
  refine ⟨fun a => if h : a ∈ U then f ⟨a, h⟩ else b₀, ?_⟩
  intro p hp
  by_contra h
  apply hgood
  refine mem_biUnion.mpr ⟨p, hp, Fintype.mem_piFinset.mpr ?_⟩
  intro a
  have hfa := Fintype.mem_piFinset.mp hf a
  split_ifs with ha
  · refine mem_erase.mpr ⟨?_, hfa⟩
    intro heq
    exact h ⟨a.val, ha, by simp only [dif_pos a.property, heq]⟩
  · exact hfa

end UnlabeledCompression
