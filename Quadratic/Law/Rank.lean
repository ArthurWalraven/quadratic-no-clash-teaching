import Quadratic.Offsets

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic

variable {q L : ℕ} {S T : Finset (Fin q)} {b c : Fin q}

def pos (S : Finset (Fin q)) (b : Fin q) := #(S.filter fun i => i < b)

theorem pos_lt (hb : b ∈ S) (h : b < c) : pos S b < pos S c := by
  apply card_lt_card
  refine ⟨fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans h⟩,?_⟩
  intro hs
  exact lt_irrefl b (mem_filter.mp (hs (mem_filter.mpr ⟨hb,h⟩))).2

theorem pos_inj (hb : b ∈ S) (hc : c ∈ S) (he : pos S b = pos S c) : b = c := by
  rcases lt_trichotomy b c with h|h|h
  · exact ((pos_lt hb h).ne he).elim
  · exact h
  exact ((pos_lt hc h).ne he.symm).elim

theorem pos_mem (hb : b ∈ S) : pos S b < #S :=
  card_lt_card ⟨filter_subset _ _,fun h => lt_irrefl b (mem_filter.mp (h hb)).2⟩

theorem pos_exists {t : ℕ} (ht : t < #S) : ∃ b ∈ S, pos S b = t := by
  have he : S.image (pos S) = range #S := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr fun b hb => mem_range.mpr (pos_mem hb)) ?_
    rw [card_range,card_image_of_injOn (fun _ hb _ hc => pos_inj hb hc)]
  exact mem_image.mp (he.symm ▸ mem_range.mpr ht)

theorem pos_eq (h : ∀ i, i < b → (i ∈ S ↔ i ∈ T)) : pos S b = pos T b := by
  have he : S.filter (· < b) = T.filter (· < b) := by
    ext i
    by_cases hi : i < b <;> simp [hi,h]
  exact congrArg card he

theorem pos_add (hb : b ∈ S) (h : b < c) :
    pos S c = pos S b + 1 + ahead S b c := by
  have he : S.filter (· < c) = insert b ((S.filter (· < b)) ∪
      (S.filter fun j => b < j ∧ j < c)) := by
    ext j
    rcases lt_trichotomy j b with hj|hj|hj
    · simp [hj,hj.ne,hj.trans h,hj.not_gt]
    · simp [hj,h,hb]
    simp [hj,hj.ne',hj.not_gt]
  have hd : Disjoint (S.filter (· < b)) (S.filter fun j => b < j ∧ j < c) := by
    refine disjoint_left.mpr fun j hj hj' => ?_
    exact (mem_filter.mp hj).2.not_ge (mem_filter.mp hj').2.1.le
  unfold pos ahead
  rw [he,card_insert_of_notMem (by simp),card_union_of_disjoint hd]
  omega

theorem epoch_lt (h : 0 < L) (t : ℕ) :
    t < (t/L+1)*L := by simpa [mul_comm] using Nat.lt_mul_div_succ t h

theorem previous_iff (h : 0 < L) (hb : b ∈ S) (hbc : b < c) :
    pos S c / L = pos S b / L + 1 ↔
      L ≤ pos S b % L + 1 + ahead S b c ∧ pos S b % L + 1 + ahead S b c < 2*L := by
  rw [pos_add hb hbc]
  have hh (t d : ℕ) : t/L = d ↔ d*L ≤ t ∧ t < (d+1)*L := by
    rw [←Nat.le_div_iff_mul_le h,←Nat.div_lt_iff_lt_mul h]
    omega
  rw [hh]
  simp only [add_mul,one_mul]
  have := Nat.div_add_mod' (pos S b) L
  omega

end Quadratic

end
