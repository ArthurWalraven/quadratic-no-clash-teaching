import Quadratic.Survival.Anchors

open Finset Filter NQT ShortRecords
open scoped Classical

noncomputable section

namespace Quadratic

variable {q m n M L : ℕ} {F K : Type} [Zero F] [Zero K] [NeZero q] [NeZero m]
    {A : Tests n q m L M F K} {P R : Word q m} {b : Fin q}
    {I : Finset (Tags q F)} {o r : ℕ}

def Tests.payload (A : Tests n q m L M F K) (o : ℕ) (P : Word q m) (r : ℕ) :=
  frame L (multiples M o P) (A.terminalCode P) r

omit [NeZero q] [NeZero m] in
theorem window_agrees (he : ∀ i : Step q, start q M o ≤ i.val → P i = R i)
    (hb : zone M b = o) : Agrees P R b := by
  intro i hi
  apply he
  rw [← hb,← hi]
  exact start_le M i

theorem Enter.test (hx : Enter A P (start q M o) I) (hb : b ∈ multiples M o P)
    (hp : pos (multiples M o P) b / L = r+1) :
    ∀ x ∈ I, ¬ A.D.hit b (version P b) (A.poly x (A.payload o P r)) := by
  intro x hi
  obtain ⟨s,W,rfl,hw,he⟩ := hx x hi
  have ha {c : Fin q} (hc : zone M c = o) := window_agrees he hc
  have hm : multiples M o P = multiples M o W := by
    ext c
    rw [mem_multiples,mem_multiples]
    exact and_congr_right (fun hc => multi_congr (fun _ hi => (ha hc).visible hi))
  have hz := (mem_multiples.mp hb).1
  have hv := (ha hz).version (mem_multiples.mp hb).2
  have ht := A.checked hw (mem_multiples.mp (hm ▸ hb)).2
  have hf : frame L (multiples M o P) (A.terminalCode W) r = A.payload o P r := by
    funext j
    apply frame_eq
    intro c hc _
    exact (A.terminalCode_eq (ha (mem_multiples.mp hc).1)).symm
  rwa [Tests.batchColor,hz,← hm,← hv,preceding_next hp,hf] at ht

theorem Enter.survives (hx : Enter A P (start q M o) I)
    (hr : (r+2)*L ≤ #(multiples M o P)) :
    Survives A.D A.poly I (A.payload o P r) := by
  have hh (j : Fin L) : ∃ b ∈ multiples M o P, pos (multiples M o P) b = (r+1)*L+j.val := by
    apply pos_exists
    refine lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) ?_
    rwa [← Nat.succ_mul]
  choose b hb he using hh
  refine ⟨(b,fun j => version P (b j)),?_,?_⟩
  · intro j l h
    have e := (he j).symm.trans ((congrArg (pos (multiples M o P)) h).trans (he l))
    exact Fin.ext (Nat.add_left_cancel e)
  intro x hi j
  exact hx.test (hb j) (quotient j (he j)).1 x hi

end Quadratic

end
