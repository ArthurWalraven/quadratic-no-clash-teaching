import Quadratic.Survival.Room
import Quadratic.Survival.Anchors

open Finset Filter NQT ShortRecords
open scoped Classical

noncomputable section

namespace Quadratic

variable {q m n M L N u : ℕ} {F K : Type} [Zero F] [Zero K] [Fintype K]
    {A : Tests n q m L M F K} {P R : Word q m} {d i : Step q}
    {X : Set (Word q m)} {o : ℕ}

theorem piece_block (hs : q = n^2) (i : Step q) :
    (block i).val = piece n i / n := by
  change i.val / q = i.val / n / n
  rw [Nat.div_div_eq_div_mul,←sq,←hs]

theorem piece_window (hs : q = n^2) (M : ℕ) (i : Step q) :
    window M i = piece n i / (M*n) := by
  rw [window,zone,piece_block hs,Nat.div_div_eq_div_mul,mul_comm M n]

def pieceEnd (n o : ℕ) (P : Word q m) :=
  if h : o/n < q then terminal P ⟨_,h⟩ else none

theorem point_eq (hv : visible P i = visible R i)
    (ht : terminal P (block i) = terminal R (block i)) : P i = R i := by
  have aux {P R : Word q m} (hv : visible P i = visible R i)
      (ht : terminal P (block i) = terminal R (block i)) (hp : P i ≠ none) : P i = R i := by
    by_cases h : later P i
    · rw [visible_eq h] at hv
      exact hv.trans (visible_eq (visible_some.mp (hv ▸ hp)).2)
    obtain ⟨g,hg⟩ := Option.ne_none_iff_exists'.mp hp
    have hh : Last P (block i) (i,g) := ⟨rfl,hg,h⟩
    exact hg.trans (terminal_some.mp (ht.symm.trans (terminal_some.mpr hh))).2.1.symm
  by_cases hp : P i = none
  · by_cases hr : R i = none
    · exact hp.trans hr.symm
    exact (aux hv.symm ht.symm hr).symm
  exact aux hv ht hp

theorem full_piece (hs : q = n^2)
    (hv : portion (piece n) o (visible P) = portion (piece n) o (visible R))
    (ht : pieceEnd n o P = pieceEnd n o R) : portion (piece n) o P = portion (piece n) o R := by
  funext i
  by_cases h : piece n i = o
  · have hh : o/n = (block i).val := by rw [← h,piece_block hs]
    have hl := congrFun hv i
    simp only [portion,if_pos h] at hl ⊢
    apply point_eq hl
    simpa only [pieceEnd,hh,dif_pos (block i).isLt,Fin.eta] using ht
  simp [portion,h]

theorem partial_piece [NeZero n] (X : Set (Word q m)) (o : ℕ) :
    Cover X (portion (piece n) o) ((m+1)^n) := by
  let f (P : Word q m) (j : Fin n) :=
    if h : o*n+j.val < levels q then P ⟨_,h⟩ else none
  have hc := Cover.of_card X f
  rw [Fintype.card_fun,Fintype.card_option,Fintype.card_fin,Fintype.card_fin] at hc
  apply hc.determines
  intro P _ R _ he
  funext i
  by_cases h : piece n i = o
  · let j : Fin n := ⟨i.val%n,Nat.mod_lt _ (NeZero.pos n)⟩
    have hh : o*n+j.val = i.val := by rw [← h]; exact Nat.div_add_mod' _ _
    simpa only [portion,if_pos h,f,hh,dif_pos i.isLt,Fin.eta] using congrFun he j
  simp [portion,h]

variable [NeZero n] [NeZero q] [NeZero m] [NeZero M]

omit [NeZero M] in
theorem Anchored.piece_cover (hx : Anchored A X d) (hp : Pressure A.D A.color N)
    (room : Room n q m N L M u K) (ho : piece n d < o) :
    Cover X (portion (piece n) o) (2^(18*u)) := by
  have hh : d.val < o*n := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mp ho
  have hc := hx.pieces hp hh
  have hs := (Cover.of_card X (pieceEnd n o)).weaken room.lsize
  refine ((hc.pair hs).determines fun _ _ _ _ he =>
    full_piece room.square (Prod.mk.inj he).1 (Prod.mk.inj he).2).weaken ?_
  exact (Nat.mul_le_mul_right _ room.nsize).trans_eq (by rw [←pow_add]; congr 1; omega)

def remaining (n M : ℕ) (d : Step q) (P : Word q m) (j : Fin (M*n)) :=
  let o := window M d * (M*n) + j.val
  if piece n d < o then portion (piece n) o P else Rec.emp

omit [NeZero M] in
theorem Anchored.remaining_cover (hx : Anchored A X d) (hp : Pressure A.D A.color N)
    (room : Room n q m N L M u K) : Cover X (remaining n M d) (2^(18*q)) := by
  have hb (j : Fin (M*n)) : Cover X (fun P => remaining n M d P j) (2^(18*u)) := by
    dsimp only [remaining]
    split_ifs with h
    · exact hx.piece_cover hp room h
    exact (Cover.singleton (fun _ _ _ _ => rfl)).weaken Nat.one_le_two_pow
  have hc := Cover.pi (f := remaining n M d) hb
  rw [prod_const,card_univ,Fintype.card_fin,←pow_mul] at hc
  refine hc.weaken (Nat.pow_le_pow_right (by decide) ?_)
  rw [room.square,show 18*u*(M*n) = 18*(M*u*n) by ring,sq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ room.small)

theorem Anchored.current_cover (hx : Anchored A X d) (hp : Pressure A.D A.color N)
    (room : Room n q m N L M u K) :
    Cover X (fun P => portion (window M) (window M d) (suffix P d)) (2^(29*q)) := by
  have hs : (m+1)^n ≤ 2^(11*q) := by
    refine (Nat.pow_le_pow_left room.osize n).trans ?_
    rw [← pow_mul,room.square,sq,mul_assoc]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (room.within.trans room.m_le_n)))
  have ht := ((partial_piece X (piece n d)).weaken hs).pair (hx.remaining_cover hp room)
  rw [←pow_add,show 11*q+18*q = 29*q by omega] at ht
  apply ht.determines
  intro P _ R _ he
  obtain ⟨hp,hr⟩ := Prod.mk.inj he
  funext i
  by_cases h : window M i = window M d
  case neg => simp [portion,h]
  simp only [portion,if_pos h]
  rcases le_or_gt i d with hi|hi
  · rw [suffix_low _ hi,suffix_low _ hi]
  rw [suffix_high _ hi,suffix_high _ hi]
  rcases (piece_mono n hi.le).lt_or_eq with hj|hj
  · let j : Fin (M*n) := ⟨piece n i % (M*n),Nat.mod_lt _ (Nat.mul_pos (NeZero.pos M) (NeZero.pos n))⟩
    have hh : window M d*(M*n)+j.val = piece n i := by
      rw [← h,piece_window room.square]
      exact Nat.div_add_mod' _ _
    have hv := congrFun hr j
    simp only [remaining,hh,if_pos hj] at hv
    simpa [portion] using congrFun hv i
  simpa only [portion,if_pos hj.symm] using congrFun hp i

end Quadratic

end
