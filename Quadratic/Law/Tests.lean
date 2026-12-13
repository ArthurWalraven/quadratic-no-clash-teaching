import Quadratic.Law.Frame
import Quadratic.Law.Regions
import Quadratic.Counts.Pressure
import Quadratic.Counts.Evaluations

/-!
For a repeated jump, both ordinary tests see the prefix ending at the
previous jump. Even when the next jump is in a new piece, the piece
test reads the old one. This makes every nonterminal letter pay for
both of its prefixes, with at most three requests per record.
-/

open Finset Filter NQT ShortRecords
open scoped Classical

noncomputable section

namespace Quadratic

structure Tests (n q m L M : ℕ) (F K : Type) where
  D : Masks q (levels q) m K
  color : Color (Tags q F) K (levels q) m
  poly : BatchTest (Tags q F) K L

namespace Tests

variable {q m n M L : ℕ} {F K : Type} [Zero F] [Zero K] [NeZero q] [NeZero m]
    (A : Tests n q m L M F K) {s t : Tags q F} {P R : Word q m}
    {i j : Step q} {b : Fin q} {g : Fin m}

def pieceColor (s : Tags q F) (P : Word q m) (i : Step q) :=
  A.color (clip (piece n i*n) s) (context (piece n) P i)

def windowColor (s : Tags q F) (P : Word q m) (i : Step q) :=
  A.color (clip (start q M (window M i)) s) (context (window M) P i)

def terminalCode (P : Word q m) (b : Fin q) := A.D.code b (lastData P b)

def batchColor (s : Tags q F) (P : Word q m) (b : Fin q) :=
  A.poly (clip (start q M (zone M b)) s)
    (preceding L (multiples M (zone M b) P) (A.terminalCode P) b)

def pass (s : Tags q F) (P : Word q m) (i : Step q) (g : Fin m) :=
  ¬ A.D.hit (block i) g (A.pieceColor s P i) ∧
  ¬ A.D.hit (block i) g (A.windowColor s P i) ∧
  (First P i → ¬ A.D.hit (block i) g (A.batchColor s P (block i)))

def Accept (s : Tags q F) (P : Word q m) : Prop :=
  ∀ i j, Adj P i j → ∀ g, P j = some g → A.pass s P i g

omit [Zero F] [Zero K] in
theorem terminalCode_eq (h : Agrees P R b) :
    A.terminalCode P b = A.terminalCode R b := by simp only [terminalCode,lastData,h.terminal]

theorem batchColor_eq (hs : Agree (start q M (zone M b)) s t) (h : ∀ c < b, Agrees P R c) :
    A.batchColor s P b = A.batchColor t R b := by
  rw [batchColor,batchColor,clip_eq.mpr hs]
  apply congrArg
  apply preceding_past
  · intro c hc
    exact mem_multiples.trans <| (and_congr_right (fun _ =>
      multi_congr (fun _ hi => (h c hc).visible hi))).trans mem_multiples.symm
  exact fun c _ hc => A.terminalCode_eq (h c hc)

theorem pass_eq (hs : Agree i.val s t) (h : ∀ a ≤ i, P a = R a) :
    A.pass s P i g ↔ A.pass t R i g := by
  have hw : Agree (start q M (window M i)) s t :=
    fun j hj => hs j (hj.trans_le (start_le M i))
  have hp : Agree (piece n i*n) s t := fun j hj => hs j (hj.trans_le (piece_le n i))
  have he := A.batchColor_eq (b := block i) hw (fun c hc a ha => h a (block_lt (ha.trans_lt hc)).le)
  have hf : First P i ↔ First R i := ⟨first_prior h,first_prior (fun a ha => (h a ha).symm)⟩
  simp only [pass,pieceColor,windowColor,context,key_of_eq h,hf,he,clip_eq.mpr hw,
    clip_eq.mpr hp]

theorem inherits (hp : A.Accept s P) (ha : Adj R i j) (hs : Agree i.val s t)
    (he : ∀ a ≤ j, P a = R a) (hg : R j = some g) : A.pass t R i g := by
  apply (A.pass_eq hs (fun a h => he a (h.trans ha.2.2.2.1.le))).mp
  exact hp _ _ (adj_prior (fun a h => (he a h).symm) ha) g ((he j le_rfl).trans hg)

theorem localize (hs : Agree (Rec.ht P - 1) s t) : A.Accept s P ↔ A.Accept t P := by
  have aux {s t : Tags q F} (hs : Agree (Rec.ht P - 1) s t) (hp : A.Accept s P) :
      A.Accept t P := by
    intro i j ha g hg
    have := Rec.lt_ht ha.2.1
    have : i.val < j.val := ha.2.2.2.1
    exact A.inherits hp ha (fun a ha => hs a (by omega)) (fun _ _ => rfl) hg
  exact ⟨aux hs,aux (fun i hi => (hs i hi).symm)⟩

theorem small (s : Tags q F) (hp : Rec.par P = Rec.emp) : A.Accept s P := by
  intro i j ha
  have := Rec.lt_ht ha.2.1
  have : i.val < j.val := ha.2.2.2.1
  exact (ha.1 (Rec.par_eq_emp_iff.mp hp i (by omega))).elim

theorem trunc (hp : A.Accept s P) (r : ℕ) : A.Accept s (Rec.truncLt r P) := by
  intro i j ha g hg
  have hj := Rec.lt_ht ha.2.1
  have hr := Rec.ht_truncLt_le r P
  exact A.inherits hp ha (fun _ _ => rfl) (fun a h => by
    rw [Rec.truncLt_apply,if_pos (show a.val < r from
      (show a.val ≤ j.val from h).trans_lt (hj.trans_le hr))]) hg

theorem checked (hp : A.Accept s P) (hm : multi P b) :
    ¬ A.D.hit b (version P b) (A.batchColor s P b) := by
  obtain ⟨i,j,rfl,ha,hf,hg⟩ := second_version hm
  exact (hp _ _ ha _ hg).2.2 hf

end Tests

end Quadratic

end
