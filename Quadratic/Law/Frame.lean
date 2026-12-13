import Quadratic.Law.Rank

open Finset
open scoped Classical

noncomputable section

namespace Quadratic

variable {K : Type} [Zero K] {q L : ℕ} {S T : Finset (Fin q)}
    {b c : Fin q} {v w : Fin q → K} {r : ℕ}

def lookup (S : Finset (Fin q)) (v : Fin q → K) (t : ℕ) :=
  if h : ∃ c ∈ S, pos S c = t then v h.choose else 0

def frame (L : ℕ) (S : Finset (Fin q)) (v : Fin q → K) (r : ℕ) (j : Fin L) :=
  lookup S v (r*L + j.val)

def preceding (L : ℕ) (S : Finset (Fin q)) (v : Fin q → K) (b : Fin q) : Fin L → K :=
  if pos S b / L = 0 then 0 else frame L S v (pos S b / L - 1)

theorem lookup_eq {t : ℕ} (hc : c ∈ S) (he : pos S c = t) : lookup S v t = v c := by
  have hh : ∃ c ∈ S, pos S c = t := ⟨_,hc,he⟩
  rw [lookup,dif_pos hh,pos_inj hh.choose_spec.1 hc (hh.choose_spec.2.trans he.symm)]

theorem past_entry {t : ℕ} (ht : t < pos S b) (h : ∀ i, i < b → (i ∈ S ↔ i ∈ T))
    (hv : ∀ i ∈ S, i < b → v i = w i) : lookup S v t = lookup T w t := by
  obtain ⟨c,hc,he⟩ := pos_exists (ht.trans_le (card_filter_le _ _))
  have hb : c < b := by
    by_contra! hbc
    have hh : pos S b ≤ pos S c := card_le_card (fun i hi =>
      mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans_le hbc⟩)
    exact ht.not_ge (he ▸ hh)
  have he' : pos T c = t := (pos_eq (S := S) (T := T) (fun i hi => h i (hi.trans hb))).symm.trans he
  rw [lookup_eq hc he,lookup_eq ((h _ hb).mp hc) he',hv c hc hb]

theorem preceding_past (h : ∀ i, i < b → (i ∈ S ↔ i ∈ T))
    (hv : ∀ i ∈ S, i < b → v i = w i) :
    preceding L S v b = preceding L T w b := by
  simp only [preceding,← pos_eq h]
  split_ifs with he
  · rfl
  funext j
  apply past_entry _ h hv
  have ht : (pos S b/L - 1)*L + L = (pos S b/L)*L := by
    rw [← Nat.succ_mul,show (pos S b/L - 1).succ = pos S b/L from Nat.sub_add_cancel (Nat.pos_of_ne_zero he)]
  have := Nat.div_mul_le_self (pos S b) L
  omega

theorem frame_eq (j : Fin L) (h : ∀ c ∈ S, pos S c = r*L + j.val → v c = w c) :
    frame L S v r j = frame L S w r j := by
  unfold frame lookup
  split_ifs with hh
  · exact h _ hh.choose_spec.1 hh.choose_spec.2
  rfl

theorem quotient (j : Fin L) {t : ℕ} (h : t = r*L + j.val) :
    t/L = r ∧ t%L = j.val := by
  have hL : 0 < L := Nat.zero_lt_of_lt j.isLt
  have hd : t/L = r := by
    rw [h,add_comm,mul_comm r L,Nat.add_mul_div_left _ _ hL,Nat.div_eq_of_lt j.isLt,zero_add]
  have hh := Nat.div_add_mod' t L
  rw [hd] at hh
  exact ⟨hd,Nat.add_left_cancel (hh.trans h)⟩

theorem own_slot [NeZero L] (hc : c ∈ S) :
    frame L S v (pos S c/L) ⟨pos S c%L,Nat.mod_lt _ (NeZero.pos L)⟩ = v c :=
  lookup_eq hc (Nat.div_add_mod' _ _).symm

theorem preceding_next (he : pos S b/L = r+1) :
    preceding L S v b = frame L S v r := by simp [preceding,he]

theorem preceding_other (h : pos S b/L ≠ pos S c/L + 1)
    (hv : ∀ i ∈ S, i ≠ c → v i = w i) : preceding L S v b = preceding L S w b := by
  unfold preceding
  split_ifs with he
  · rfl
  funext j
  apply frame_eq
  rintro i hi hh
  refine hv i hi ?_
  rintro rfl
  apply h
  rw [(quotient j hh).1]
  exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero he)).symm

end Quadratic

end
