import Quadratic.Survival.Room
import Quadratic.Survival.Terminal

open Finset Filter NQT ShortRecords
open scoped Classical

noncomputable section

namespace Quadratic

variable {q m n M L N u : ℕ} {F K : Type} [Zero F] [Field K] [Fintype K]
    [NeZero q] [NeZero m] [NeZero L] [NeZero M]
    {A : Tests n q m L M F K} {P R : Word q m} {d : Step q}
    {X : Set (Word q m)} {o : ℕ}

namespace Tests

def packet (A : Tests n q m L M F K) (u o : ℕ) (P : Word q m) :=
  let v := #(multiples M o P)
  let stream (r : Fin u) := if (r.val+2)*L ≤ v then A.payload o P r.val else 0
  (stream,A.payload o P (v/L),A.payload o P (v/L - 1))

omit [NeZero M] [NeZero L] in
theorem packet_cover (room : Room n q m N L M u K)
    (hx : Anchored A X d) (hp : GoodTest A.D A.poly) (ho : d.val < start q M o) :
    Cover X (A.packet u o) (2^(523*M)) := by
  obtain ⟨I,hi,he⟩ := hx _ ho
  have hc : Cover X (fun P => (A.packet u o P).1) (2^(401*M)) := by
    have hb (j : Fin u) : Cover X (fun P => (A.packet u o P).1 j) (2^(401*L)) := by
      refine ⟨insert 0 (univ.filter (Survives A.D A.poly I)),?_,?_⟩
      · have hL := room.counts.lpos
        refine (card_insert_le _ _).trans ((Nat.add_le_add_right (hp.short I hi) 1).trans ?_)
        have hh : 1 ≤ 2^(400*L) := Nat.one_le_two_pow
        exact (show 2^(400*L)+1 ≤ 2^(400*L+1) by rw [pow_succ]; omega).trans
          (Nat.pow_le_pow_right (by decide) (by omega))
      intro P hP
      dsimp only [packet]
      split_ifs with h
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,(he P hP).survives h⟩)
      exact mem_insert_self _ _
    have ht := Cover.pi (f := fun P => (A.packet u o P).1) hb
    simpa only [prod_const,card_univ,Fintype.card_fin,←pow_mul,room.width,mul_assoc] using ht
  have h₀ := (Cover.of_card X (fun P => (A.packet u o P).2.1)).weaken room.fsize
  have h₁ := (Cover.of_card X (fun P => (A.packet u o P).2.2)).weaken room.fsize
  exact (hc.pair (h₀.pair h₁)).weaken (by rw [←pow_add,←pow_add]; exact le_of_eq (by congr 1; omega))

omit [Zero F] in
theorem payload_eq (room : Room n q m N L M u K) (hm : multiples M o P = multiples M o R)
    (he : A.packet u o P = A.packet u o R) {r : ℕ} (hr : r*L < #(multiples M o P)) :
    A.payload o P r = A.payload o R r := by
  let v := #(multiples M o P)
  have hc : #(multiples M o R) = v := congrArg card hm.symm
  have hv : v ≤ L*u := (multiples_size _ _).trans_eq room.width
  have hu : r < u := Nat.lt_of_mul_lt_mul_right (by rw [mul_comm u]; exact hr.trans_le hv)
  have hd : r ≤ v/L := (Nat.le_div_iff_mul_le (NeZero.pos L)).mpr hr.le
  dsimp only [packet] at he
  rw [hc] at he
  by_cases h : (r+2)*L ≤ v
  · have hh := congrFun (Prod.mk.inj he).1 ⟨r,hu⟩
    simpa only [show #(multiples M o P) = v from rfl,if_pos h] using hh
  have hh : v/L < r+2 := (Nat.div_lt_iff_lt_mul (NeZero.pos L)).mpr (lt_of_not_ge h)
  obtain h|h : r = v/L ∨ r = v/L - 1 := by omega
  · rw [h]
    exact (Prod.mk.inj (Prod.mk.inj he).2).1
  rw [h]
  exact (Prod.mk.inj (Prod.mk.inj he).2).2

omit [Zero F] in
theorem terminal_eq (room : Room n q m N L M u K) (hm : multiples M o P = multiples M o R)
    (he : A.packet u o P = A.packet u o R) {b : Fin q} (hb : b ∈ multiples M o P) :
    terminal P b = terminal R b := by
  let t := pos (multiples M o P) b
  have hh := payload_eq room hm he ((Nat.div_mul_le_self t L).trans_lt (pos_mem hb))
  dsimp only [payload] at hh
  rw [← hm] at hh
  have hv := congrFun hh ⟨t%L,Nat.mod_lt _ (NeZero.pos L)⟩
  have ht : A.terminalCode P b = A.terminalCode R b :=
    (own_slot hb).symm.trans (hv.trans (own_slot hb))
  have hl := (A.D.code b).injective ht
  obtain ⟨x,hx⟩ := exists_last (multi_occ (mem_multiples.mp hb).2)
  obtain ⟨y,hy⟩ := exists_last (multi_occ (mem_multiples.mp (hm ▸ hb)).2)
  rw [terminal_some.mpr hx,terminal_some.mpr hy]
  simpa only [lastData,terminal_some.mpr hx,terminal_some.mpr hy,Option.getD_some,
    Option.some.injEq] using hl

end Tests

end Quadratic

end
