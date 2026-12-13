import Quadratic.Law.Tests

/-!
Two records may differ in singletons and in the terminal of one
distinguished multiple block. Only checks in the next batch can see
the exceptional terminal.
-/

open Finset Filter NQT ShortRecords
open scoped Classical

noncomputable section

namespace Quadratic

variable {q m n M L : ℕ} {F K : Type} [Zero F] [Zero K] [NeZero q] [NeZero m]
    {A : Tests n q m L M F K} {s : Tags q F} {P R : Word q m}
    {b c : Fin q} {i j : Step q}

def watch (M L : ℕ) (P : Word q m) (b c : Fin q) :=
  let T := multiples M (zone M b) P
  c ∈ T ∧ b < c ∧ pos T c / L = pos T b / L + 1

structure MatchExcept (P R : Word q m) (b : Fin q) : Prop where
  seen : visible P = visible R
  other : ∀ c, c ≠ b → multi P c → Agrees P R c

omit [NeZero q] [NeZero m] in
theorem MatchExcept.symm (h : MatchExcept P R b) : MatchExcept R P b :=
  ⟨h.seen.symm,fun c hc hm =>
    (h.other c hc ((multi_congr fun _ _ => congrFun h.seen _).mpr hm)).symm⟩

namespace Tests

def delayed (A : Tests n q m L M F K) (s : Tags q F) (P : Word q m) (b : Fin q) :=
  ∃ c, watch M L P b c ∧ A.D.hit c (version P c) (A.batchColor s P c)

theorem no_delay (h : A.Accept s P) (b : Fin q) : ¬ A.delayed s P b := by
  rintro ⟨c,hc,hh⟩
  exact A.checked h (mem_multiples.mp hc.1).2 hh

theorem batch_same (h : MatchExcept P R b)
    (hx : Agrees P R b ∨ ¬watch M L P b c) (hm : multi P c) :
    A.batchColor s P c = A.batchColor s R c := by
  let T := multiples M (zone M c) P
  have ha (i : Fin q) (hi : i ∈ T) (hn : i ≠ b) :
      A.terminalCode P i = A.terminalCode R i :=
    A.terminalCode_eq (h.other i hn (mem_multiples.mp hi).2)
  rw [batchColor,batchColor,← multiples_visible M (zone M c) h.seen]
  apply congrArg
  by_cases hbc : b < c
  case neg =>
    exact preceding_past (fun _ _ => Iff.rfl)
      (fun i hi hic => ha i hi (fun e => hbc (e ▸ hic)))
  by_cases hv : pos T c / L = pos T b / L + 1
  case neg => exact preceding_other hv ha
  apply preceding_past (fun _ _ => Iff.rfl)
  intro i hi _
  by_cases e : i = b
  · subst i
    have hz := (mem_multiples.mp hi).1
    have hw : watch M L P b c := by
      unfold watch
      rw [hz]
      exact ⟨mem_multiples.mpr ⟨rfl,hm⟩,hbc,hv⟩
    exact A.terminalCode_eq (hx.resolve_right (not_not.mpr hw))
  exact ha _ hi e

def localPass (A : Tests n q m L M F K) (s : Tags q F) (P : Word q m) (b : Fin q) :=
  ∀ i j, block i = b → Adj P i j → ∀ g, P j = some g → A.pass s P i g

theorem accept_of (h : MatchExcept P R b) (hp : A.Accept s P)
    (hb : A.localPass s R b) (hd : Agrees P R b ∨ ¬ A.delayed s R b) : A.Accept s R := by
  intro i j hr g hg
  by_cases he : block i = b
  · exact hb _ _ he hr _ hg
  have hm : multi R (block i) := ⟨i,rfl,hr.visible⟩
  have ha := h.symm.other _ he hm
  have hi := ha.adj hr
  have hh := hp _ _ hi g ((ha _ hr.2.2.1.symm).symm.trans hg)
  have hc (r : Step q → ℕ) : context r R i = context r P i := by
    rw [paid_context r hr.later,paid_context r hi.later,h.seen]
  refine ⟨?_,?_,fun hf => ?_⟩
  · rw [pieceColor,hc]
    exact hh.1
  · rw [windowColor,hc]
    exact hh.2.1
  have hv : Second R (block i) g := ⟨i,j,rfl,hr,hf,hg⟩
  by_cases hww : Agrees R P b ∨ ¬watch M L R b (block i)
  · rw [batch_same h.symm hww hm]
    exact hh.2.2 (ha.first hf)
  push Not at hww
  have hn := hd.resolve_left (fun h => hww.1 h.symm)
  exact fun hf' => hn ⟨_,hww.2,by rwa [hv.version]⟩

end Tests

end Quadratic

end
