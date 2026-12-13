import Quadratic.Interface
import ShortRecords.Singleton

open Finset Filter NQT ShortRecords
open scoped Classical

noncomputable section

namespace Quadratic

abbrev Tags (q : ℕ) (F : Type) := Name (levels q) F

variable {q k m n M : ℕ} {F : Type} {s t : Name k F} {h : ℕ}
    {P R : Word q m} {i j : Step q} {b : Fin q}

def clip [Zero F] (h : ℕ) (s : Name k F) : Name k F :=
  fun i => if i.val < h then s i else 0

theorem clip_eq [Zero F] : clip h s = clip h t ↔ Agree h s t := by
  constructor
  · intro he i hi
    simpa [clip,hi] using congrFun he i
  intro he
  funext i
  by_cases hi : i.val < h
  · simp [clip,hi,he i hi]
  simp [clip,hi]

def zone (M : ℕ) (b : Fin q) := b.val / M
def window (M : ℕ) (i : Step q) := zone M (block i)
def start (q M o : ℕ) := o*M*q
def piece (n : ℕ) (i : Step q) := i.val / n

theorem window_div (M : ℕ) (i : Step q) : window M i = i.val / (M*q) := by
  simp only [window,zone,block,Nat.div_div_eq_div_mul,Nat.mul_comm]

theorem start_le (M : ℕ) (i : Step q) : start q M (window M i) ≤ i.val := by
  rw [start,window_div,mul_assoc]
  exact Nat.div_mul_le_self _ _

theorem piece_le (n : ℕ) (i : Step q) : piece n i*n ≤ i.val := Nat.div_mul_le_self _ _

theorem window_mono (M : ℕ) (hi : i ≤ j) : window M i ≤ window M j :=
  Nat.div_le_div_right (block_mono hi)

theorem piece_mono (n : ℕ) (hi : i ≤ j) : piece n i ≤ piece n j :=
  Nat.div_le_div_right hi

def portion (r : Step q → ℕ) (o : ℕ) (P : Word q m) : Word q m :=
  fun i => if r i = o then P i else none

def context (r : Step q → ℕ) (P : Word q m) (i : Step q) :=
  portion r (r i) (key P i).2.1

theorem paid_context (r : Step q → ℕ) (hl : later P i) :
    context r P i = Rec.truncLt (i.val+1) (portion r (r i) (visible P)) := by
  funext a
  by_cases hai : a ≤ i
  · have hh : a.val < i.val+1 := Nat.lt_succ_iff.mpr hai
    rcases (block_mono hai).lt_or_eq with h|h
    · simp [context,portion,key,h,hh]
    have ha : later P a := by
      obtain ⟨j,hb,hj,hp⟩ := hl
      exact ⟨j,hb.trans h.symm,hai.trans_lt hj,hp⟩
    simp [context,portion,key,h,hh,hai,visible_eq ha]
  have hb : ¬block a < block i := fun h => hai (block_lt h).le
  have hh : ¬a.val < i.val+1 := mt Nat.lt_succ_iff.mp hai
  simp [context,portion,key,hb,hai,hh]

def blocks (M o : ℕ) (q : ℕ) := univ.filter fun b : Fin q => zone M b = o

def multiples (M o : ℕ) (P : Word q m) := (blocks M o q).filter (multi P)

theorem mem_blocks {o : ℕ} : b ∈ blocks M o q ↔ zone M b = o := by simp [blocks]

theorem mem_multiples {o : ℕ} : b ∈ multiples M o P ↔ zone M b = o ∧ multi P b := by
  simp [multiples,mem_blocks]

theorem multiples_visible (M o : ℕ) (h : visible P = visible R) :
    multiples M o P = multiples M o R := by
  ext b
  simp only [mem_multiples,multi,h]

theorem blocks_size [NeZero M] (o : ℕ) : #(blocks M o q) ≤ M := by
  have hi : Set.InjOn (slot M) (↑(blocks M o q) : Set (Fin q)) := by
    intro b hb c hc he
    have hh := origin_add M b
    have hk := origin_add M c
    rw [he,show origin M b = o*M by rw [← mem_blocks.mp hb];rfl] at hh
    rw [show origin M c = o*M by rw [← mem_blocks.mp hc];rfl] at hk
    exact Fin.ext (hh.symm.trans hk)
  rw [←card_image_of_injOn hi]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem multiples_size [NeZero M] (o : ℕ) (P : Word q m) : #(multiples M o P) ≤ M :=
  (card_filter_le _ _).trans (blocks_size _)

end Quadratic

end
