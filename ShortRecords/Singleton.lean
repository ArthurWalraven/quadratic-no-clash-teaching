import ShortRecords.Terminal
import ShortRecords.Active

open Finset NQT
open scoped Classical

noncomputable section

namespace ShortRecords

variable {q m R r L : ℕ} {K : Type} [Field K]
  {i a j : Step q} {b : Fin q} {P w : Word q m}

theorem Adj.left_eq (h : Adj P i j) (h' : Adj P a j) : i = a := by
  rcases lt_trichotomy i a with hi|hi|hi
  · exact (h'.1 (h.2.2.2.2 _ hi h'.2.2.2.1)).elim
  · exact hi
  · exact (h.1 (h'.2.2.2.2 _ hi h.2.2.2.1)).elim

theorem single_left (hm : ¬multi P b) (hi : block i = b) (hj : block j = b)
    (hp : P i ≠ none) (hp' : P j ≠ none) : i = j := by
  rcases lt_trichotomy i j with hij|hij|hij
  · exact (hm ⟨i,hi,visible_some.mpr ⟨hp,later_of_lt hij (hi.trans hj.symm) hp'⟩⟩).elim
  · exact hij
  · exact (hm ⟨j,hj,visible_some.mpr ⟨hp',later_of_lt hij (hj.trans hi.symm) hp⟩⟩).elim

variable [NeZero q] [NeZero m] [NeZero L]

def lastData (P : Word q m) (b : Fin q) : Step q × Fin m :=
  (terminal P b).getD (⟨0,pow_pos (NeZero.pos q) 2⟩,0)

namespace Law

variable (A : Law q m R r L K)

def localTests (P w : Word q m) : Bool × Bool :=
  let x := lastData P (home w)
  (decide (A.pass (A.color (activeKey w)) x.2 (x.1.val + 1 - Rec.ht w)),
    decide (A.read w (home w) ∈ cube (A.F x.2)))

theorem local_iff : A.Local P w ↔ P (tip w) = none ∧
    ∀ i j, block i = home w → Adj (follow w P) i j → ∀ g, follow w P j = some g →
      A.pass (A.color (key (follow w P) i)) g (j.val-i.val) ∧
      (First (follow w P) i → A.read (follow w P) (home w) ∉ cube (A.F g)) := by
  constructor
  · rintro ⟨hp,ho,hc⟩
    refine ⟨hp,fun i j hi ha g hg => ⟨ho _ _ hi ha _ hg,fun hf => ?_⟩⟩
    have hh : Second (follow w P) (home w) g := ⟨i,j,hi,ha,hf,hg⟩
    rw [← hh.version]
    exact hc hh.multi
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun i j hi ha g hg => (h i j hi ha g hg).1,fun hm => ?_⟩
    obtain ⟨i,j,hi,ha,hf,hg⟩ := second_version hm
    exact (h _ _ hi ha _ hg).2 hf

theorem local_single (hw : w ∈ A.tree) (hne : w ≠ Rec.emp) (hl : later P (tip w))
    (hm : ¬multi P (home w)) :
    A.Local P w ↔ (A.localTests P w).1 = true ∧
      (First w (tip w) → (A.localTests P w).2 = false) := by
  obtain ⟨j,hj,hij,hp⟩ := hl
  obtain ⟨g,hg⟩ := Option.ne_none_iff_exists'.mp hp
  have hh : Last P (home w) (j,g) :=
    ⟨hj,hg,fun h => hm ⟨j,hj,visible_some.mpr ⟨hp,h⟩⟩⟩
  have he : P (tip w) = none := Classical.byContradiction fun h =>
    hij.ne (single_left hm rfl hj h hp)
  have hy : follow w P j = some g := (splice_high _ _ hij).trans hg
  have ha : Adj (follow w P) (tip w) j := by
    refine ⟨by rw [follow_low _ _ le_rfl];exact tip_mem hne,by simp [hy],hj.symm,hij,?_⟩
    intro a hi ha
    rw [follow,splice_high _ _ hi]
    exact Classical.byContradiction fun h =>
      ha.ne (single_left hm (step_between hi.le ha.le hj.symm) hj h hp)
  have hpref : ∀ a, a ≤ tip w → follow w P a = w a := fun _ h => follow_low _ _ h
  have hr : A.read (follow w P) (home w) = A.read w (home w) :=
    A.read_eq fun _ h => follow_below _ _ h
  rw [A.local_iff]
  simp only [localTests,lastData,terminal_some.mpr hh,Option.getD_some,activeKey,
    ← tip_ht hne,Nat.add_sub_add_right,decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · rintro ⟨_,h⟩
    have hx := h _ _ rfl ha _ hy
    rw [key_of_eq hpref,hr] at hx
    exact ⟨hx.1,fun hf => hx.2 (first_prior (fun _ h => (hpref _ h).symm) hf)⟩
  · intro hx
    refine ⟨he,?_⟩
    intro i a hi hia g' hg'
    rcases le_or_gt a (tip w) with hb|hb
    · rw [← hi]
      exact A.inherits (A.mem_tree.mp hw) hia (fun _ h => (hpref _ (h.trans hb)).symm) _ hg'
    have hpa : P a ≠ none := by rw [← splice_high w P hb];exact hia.2.1
    obtain rfl := single_left hm (hia.2.2.1.symm.trans hi) hj hpa hp
    obtain rfl := hia.left_eq ha
    obtain rfl := Option.some.inj (hg'.symm.trans hy)
    rw [key_of_eq hpref,hr]
    exact ⟨hx.1,fun hf => hx.2 (first_prior hpref hf)⟩

end Law

end ShortRecords
