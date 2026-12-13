import ShortRecords.State

open Finset NQT
open scoped Classical

noncomputable section

namespace ShortRecords

variable {q m : ℕ} {P R S : Word q m} {i j a : Step q} {b : Fin q} {s t : ℕ}

def Agrees (P R : Word q m) (b : Fin q) := ∀ a, block a = b → P a = R a

theorem Agrees.symm (h : Agrees P R b) : Agrees R P b :=
  fun i hi => (h i hi).symm

theorem Agrees.occ (h : Agrees P R b) : occ P b ↔ occ R b := by
  constructor
  · rintro ⟨i,hi,hp⟩
    exact ⟨i,hi,by rwa [← h i hi]⟩
  · rintro ⟨i,hi,hp⟩
    exact ⟨i,hi,by rwa [h i hi]⟩

theorem Agrees.later (h : Agrees P R b) (hi : block i = b) : later P i ↔ later R i := by
  constructor
  · rintro ⟨j,hj,hij,hp⟩
    exact ⟨j,hj,hij,by rwa [← h j (hj.trans hi)]⟩
  · rintro ⟨j,hj,hij,hp⟩
    exact ⟨j,hj,hij,by rwa [h j (hj.trans hi)]⟩

theorem Agrees.visible (h : Agrees P R b) (hi : block i = b) : visible P i = visible R i := by
  simp only [ShortRecords.visible,h.later hi,h i hi]

theorem Agrees.adj (h : Agrees P R (block i)) (hp : Adj P i j) : Adj R i j := by
  obtain ⟨h₁,h₂,he,hij,hm⟩ := hp
  exact ⟨by rwa [← h i rfl],by rwa [← h j he.symm],he,hij,fun a ha ha' => by
    rw [← h a (step_between ha.le ha'.le he),hm a ha ha']⟩

theorem Agrees.first (h : Agrees P R (block i)) (hp : First P i) : First R i :=
  fun a ha ha' => (h a ha).symm.trans (hp a ha ha')

theorem prior_of_agrees (h : ∀ b : Fin q, b.val < t → Agrees P R b) :
    prior P t = prior R t :=
  prior_eq.mpr ⟨fun _ hi => (h _ hi).visible rfl,fun _ hb => (h _ hb).occ⟩

theorem key_of_eq (h : ∀ a, a ≤ i → P a = R a) : key P i = key R i :=
  key_eq.mpr ⟨prior_of_agrees fun _ hb a ha => h a (block_lt (ha.trans_lt hb)).le,
    fun a _ ha => h a ha⟩

theorem adj_prior (h : ∀ a, a ≤ j → P a = R a) (hp : Adj P i j) : Adj R i j :=
  ⟨by rw [← h i hp.2.2.2.1.le]; exact hp.1,by rw [← h j le_rfl]; exact hp.2.1,
   hp.2.2.1,hp.2.2.2.1, fun a ha ha' => (h a ha'.le).symm.trans (hp.2.2.2.2 a ha ha')⟩

theorem first_prior (h : ∀ a, a ≤ i → P a = R a) (hp : First P i) : First R i :=
  fun a ha ha' => (h a ha'.le).symm.trans (hp a ha ha')

def Last (P : Word q m) (b : Fin q) (x : Step q × Fin m) :=
  block x.1 = b ∧ P x.1 = some x.2 ∧ ¬ later P x.1

def terminal (P : Word q m) (b : Fin q) : Slot (levels q) m :=
  if h : ∃ x, Last P b x then some h.choose else none

theorem Last.bound {x : Step q × Fin m} (h : Last P b x)
    (hi : block i = b) (hp : P i ≠ none) : i ≤ x.1 :=
  le_of_not_gt fun he => h.2.2 ⟨i,hi.trans h.1.symm,he,hp⟩

theorem Last.unique {x y : Step q × Fin m} (hx : Last P b x) (hy : Last P b y) : x = y := by
  have he := le_antisymm (hy.bound hx.1 (by simp [hx.2.1])) (hx.bound hy.1 (by simp [hy.2.1]))
  exact Prod.ext he <| Option.some.inj (hx.2.1.symm.trans ((congrArg P he).trans hy.2.1))

theorem terminal_some {x : Step q × Fin m} : terminal P b = some x ↔ Last P b x := by
  unfold terminal
  split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec,fun hx => h.choose_spec.unique hx⟩
  · exact iff_of_false (by simp) fun hx => h ⟨x,hx⟩

theorem exists_last (h : occ P b) : ∃ x, Last P b x := by
  let S := univ.filter fun i => block i = b ∧ P i ≠ none
  obtain ⟨i,hi⟩ := h
  have hS : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let j := S.max' hS
  have hj : j ∈ S := S.max'_mem hS
  obtain ⟨hb,hp⟩ := (mem_filter.mp hj).2
  obtain ⟨g,hg⟩ := Option.ne_none_iff_exists'.mp hp
  refine ⟨(j,g),hb,hg,?_⟩
  rintro ⟨a,ha,hja,hp'⟩
  exact (not_lt_of_ge (S.le_max' a (mem_filter.mpr ⟨mem_univ _,ha.trans hb,hp'⟩))) hja

theorem terminal_none : terminal P b = none ↔ ¬ occ P b := by
  constructor
  · intro hn h
    obtain ⟨x,hx⟩ := exists_last h
    rw [terminal_some.mpr hx] at hn
    contradiction
  · intro hn
    by_contra ht
    obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp ht
    obtain ⟨h₁,h₂,_⟩ := terminal_some.mp hx
    exact hn ⟨_,h₁,by simp [h₂]⟩

theorem Agrees.terminal (h : Agrees P R b) : terminal P b = terminal R b := by
  by_cases ho : ShortRecords.occ P b
  · obtain ⟨x,hx⟩ := exists_last ho
    rw [terminal_some.mpr hx,eq_comm,terminal_some]
    exact ⟨hx.1,(h _ hx.1).symm.trans hx.2.1,mt (h.later hx.1).mpr hx.2.2⟩
  · rw [terminal_none.mpr ho,terminal_none.mpr (mt h.occ.mpr ho)]

theorem agrees_of_terminal (h : ∀ a, block a = b → visible P a = visible R a)
    (ht : terminal P b = terminal R b) : Agrees P R b := by
  have aux {P R : Word q m} (h : ∀ a, block a = b → visible P a = visible R a)
      (ht : terminal P b = terminal R b) (a : Step q) (ha : block a = b)
      (hp : P a ≠ none) : P a = R a := by
    by_cases hl : later P a
    · have h' := h a ha
      rw [visible_eq hl] at h'
      exact h'.trans (visible_eq (visible_some.mp (h' ▸ hp)).2)
    · obtain ⟨g,hg⟩ := Option.ne_none_iff_exists'.mp hp
      have hh : Last P b (a,g) := ⟨ha,hg,hl⟩
      exact hg.trans (terminal_some.mp (ht.symm.trans (terminal_some.mpr hh))).2.1.symm
  intro a ha
  by_cases hp : P a = none
  · by_cases hr : R a = none
    · exact hp.trans hr.symm
    · exact (aux (fun i hi => (h i hi).symm) ht.symm a ha hr).symm
  exact aux h ht a ha hp

theorem multi_occ (h : multi P b) : occ P b := by
  obtain ⟨i,hi,hv⟩ := h
  exact ⟨i,hi,(visible_some.mp hv).1⟩

theorem multi_congr (h : ∀ a, block a = b → visible P a = visible R a) :
    multi P b ↔ multi R b := by
  constructor
  · rintro ⟨i,hi,hv⟩
    exact ⟨i,hi,by rwa [← h i hi]⟩
  · rintro ⟨i,hi,hv⟩
    exact ⟨i,hi,by rwa [h i hi]⟩

end ShortRecords
