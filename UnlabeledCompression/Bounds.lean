import UnlabeledCompression.Coloring
import Mathlib.Data.Finset.Sort

/-!
# Counting messages, trace tables and coloring requests

The slots of an old message are pairs of a zero-based position and a label. Allowing
both labels at a position only increases the count. The sparse subset bound uses the
binomial expansion with integer weights, so all the estimates here are over `ℕ`.
-/

open Finset

namespace UnlabeledCompression

variable {A : Type*} [DecidableEq A]

/-- Words of length at most `n` over a finite alphabet. -/
def upTo (U : Finset A) : ℕ → Finset (List A)
  | 0 => {[]}
  | n + 1 => insert [] ((U ×ˢ upTo U n).image (fun p => p.1 :: p.2))

@[simp] theorem mem_upTo {U : Finset A} {n : ℕ} {w : List A} :
    w ∈ upTo U n ↔ w.length ≤ n ∧ ∀ x ∈ w, x ∈ U := by
  induction n generalizing w with
  | zero => cases w <;> simp [upTo]
  | succ n ih =>
    cases w <;> simp [upTo, ih, and_assoc, and_left_comm, and_comm]

theorem card_upTo (U : Finset A) (n : ℕ) :
    (upTo U n).card ≤ (U.card + 1) ^ n := by
  induction n with
  | zero => simp [upTo]
  | succ n ih =>
    rw [upTo, pow_succ', add_mul, one_mul]
    refine (card_insert_le _ _).trans (Nat.add_le_add ?_ (Nat.pow_pos (Nat.succ_pos _)))
    refine card_image_le.trans ?_
    rw [card_product]
    exact Nat.mul_le_mul_left _ ih

theorem card_bits (n : ℕ) :
    (upTo (univ : Finset Bool) n).card ≤ 2 ^ (2 * n) := by
  rw [pow_mul]
  refine (card_upTo ..).trans (Nat.pow_le_pow_left ?_ _)
  simp

private theorem sparse_bound (U : Finset A) (s k : ℕ) (hU : U.card = 170 * s) :
    (U.powerset.filter (fun t => t.card ≤ k)).card ≤ 3 ^ s * 170 ^ k := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 170 ^ U.card from Nat.pow_pos (by decide))
  calc
    _ = ∑ _t ∈ U.powerset.filter (fun t => t.card ≤ k), 170 ^ U.card := by simp
    _ ≤ ∑ t ∈ U.powerset.filter (fun t => t.card ≤ k), 170 ^ k * 170 ^ (U \ t).card := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨htU, htk⟩ := mem_filter.mp ht
      rw [← pow_add, card_sdiff_of_subset (mem_powerset.mp htU)]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ t ∈ U.powerset, 170 ^ k * 170 ^ (U \ t).card :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = 170 ^ k * 171 ^ U.card := by
      rw [← Finset.mul_sum]
      congr 1
      have he := (Finset.prod_add (fun _ => (1 : ℕ)) (fun _ => 170) U).symm
      simp only [prod_const, one_pow, one_mul] at he
      exact he
    _ ≤ 170 ^ k * (3 * 170 ^ 170) ^ s := by
      rw [hU, pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 3 ^ s * 170 ^ k * 170 ^ U.card := by
      rw [hU, mul_pow, pow_mul]
      ring

abbrev Message := Finset (ℕ × Bool) × List Bool
abbrev Table := Finset (List Bool)

def slots (n : ℕ) : Finset (ℕ × Bool) := range n ×ˢ univ

def messages (k b : ℕ) : Finset Message :=
  ((slots (85 * (k + b))).powerset.filter (fun t => t.card ≤ k)) ×ˢ upTo univ b

@[simp] theorem mem_messages {k b : ℕ} {m : Message} :
    m ∈ messages k b ↔ (m.1 ⊆ slots (85 * (k + b)) ∧ m.1.card ≤ k) ∧ m.2.length ≤ b := by
  simp [messages]

theorem messages_nonempty (k b : ℕ) : (messages k b).Nonempty :=
  ⟨(∅, []), by simp⟩

theorem card_messages (k b : ℕ) : (messages k b).card ≤ 2 ^ (10 * (k + b)) := by
  have hc : (slots (85 * (k + b))).card = 170 * (k + b) := by
    simp [slots]
    omega
  rw [messages, card_product]
  calc
    _ ≤ 3 ^ (k + b) * 170 ^ k * 2 ^ (2 * b) :=
      Nat.mul_le_mul (sparse_bound _ _ _ hc) (card_bits _)
    _ ≤ 3 ^ (k + b) * 170 ^ k * 170 ^ b := by
      rw [pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = (3 * 170) ^ (k + b) := by rw [mul_pow, pow_add 170, mul_assoc]
    _ ≤ 2 ^ (10 * (k + b)) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by decide) _

/-- All tables on at most `85s` columns with at most `2^(10s)` distinct rows.
Rows need not have the same length for this upper bound. -/
def tables (s : ℕ) : Finset Table :=
  (upTo (upTo univ (85 * s)) (2 ^ (10 * s))).image List.toFinset

theorem mem_tables {F : Table} {s : ℕ} (hcard : F.card ≤ 2 ^ (10 * s))
    (hw : ∀ w ∈ F, w.length ≤ 85 * s) : F ∈ tables s := by
  refine mem_image.mpr ⟨F.toList, mem_upTo.mpr ⟨by simpa using hcard, ?_⟩, toList_toFinset F⟩
  intro w h
  simpa using hw w (mem_toList.mp h)

theorem card_tables (s : ℕ) :
    (tables s).card ≤ 2 ^ ((170 * s + 1) * 2 ^ (10 * s)) := by
  refine card_image_le.trans ((card_upTo ..).trans ?_)
  rw [pow_mul 2 (170 * s + 1)]
  refine Nat.pow_le_pow_left ?_ _
  have hw := card_bits (85 * s)
  rw [show 2 * (85 * s) = 170 * s by omega] at hw
  rw [pow_succ]
  have hp : 0 < 2 ^ (170 * s) := Nat.pow_pos (by decide)
  omega

private theorem scale {s : ℕ} (hs : 0 < s) : 350 * s + 1 < 2 ^ (9 * s) := by
  rw [pow_mul]
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ]
    omega

theorem request_count {k b : ℕ} (hs : 0 < k + b) :
    ((upTo (univ : Finset Bool) (85 * (k + b))).card * (tables (k + b)).card) *
      (messages k b).card < 2 ^ (2 ^ (19 * (k + b))) := by
  refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (card_bits _) (card_tables _))
    (card_messages _ _)) ?_
  rw [← pow_add, ← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  generalize k + b = s at *
  have hp : 1 ≤ 2 ^ (10 * s) := Nat.pow_pos (by decide)
  calc
    _ ≤ (350 * s + 1) * 2 ^ (10 * s) := by nlinarith
    _ < 2 ^ (9 * s) * 2 ^ (10 * s) := Nat.mul_lt_mul_of_pos_right (scale hs) hp
    _ = 2 ^ (19 * s) := by rw [← pow_add, show 9 * s + 10 * s = 19 * s by omega]

theorem choice_budget {s : ℕ} (hs : 0 < s) :
    2 ^ (10 * s) * 2 ^ (28 * s) + 2 ^ (31 * s) * 2 ^ (10 * s) ≤ 3 ^ (28 * s) := by
  rw [← pow_add, ← pow_add]
  calc
    _ ≤ 2 ^ (41 * s) + 2 ^ (41 * s) := Nat.add_le_add
      (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ 2 ^ (42 * s) := by
      rw [← mul_two, ← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 3 ^ (28 * s) := by
      rw [pow_mul, pow_mul]
      exact Nat.pow_le_pow_left (by decide) _

end UnlabeledCompression
