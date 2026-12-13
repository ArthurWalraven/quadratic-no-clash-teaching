import ShortRecords.Blocks

open Finset NQT
open scoped Classical

noncomputable section

namespace ShortRecords

variable {q m : ℕ} {P R : Word q m} {i j : Step q} {b : Fin q} {g g' : Fin m}

def Second (P : Word q m) (b : Fin q) (g : Fin m) :=
  ∃ i j, block i = b ∧ Adj P i j ∧ First P i ∧ P j = some g

def version [NeZero m] (P : Word q m) (b : Fin q) : Fin m :=
  if h : ∃ g, Second P b g then h.choose else 0

def stored [NeZero m] (P : Word q m) (b : Fin q) : Option (Fin m) :=
  if multi (visible P) b then some (version (visible P) b) else none

def temp (P : Word q m) (b : Fin q) : Slot (levels q) m :=
  if multi P b then terminal P b else none

theorem Second.multi (h : Second P b g) : multi P b := by
  obtain ⟨i,_,hi,ha,_⟩ := h
  exact ⟨i,hi,ha.visible⟩

theorem exists_second (h : multi P b) : ∃ g, Second P b g := by
  obtain ⟨i,hi,hv⟩ := h
  obtain ⟨hp,j,hj,hij,hj'⟩ := visible_some.mp hv
  let S := univ.filter fun a => block a = b ∧ P a ≠ none
  have hm : i ∈ S := mem_filter.mpr ⟨mem_univ _,hi,hp⟩
  let a := S.min' ⟨i,hm⟩
  have ham : a ∈ S := S.min'_mem ⟨i,hm⟩
  obtain ⟨ha,hp'⟩ := (mem_filter.mp ham).2
  have hal : later P a :=
    ⟨j,hj.trans (hi.trans ha.symm),(S.min'_le i hm).trans_lt hij,hj'⟩
  obtain ⟨d,hd⟩ := exists_adj (visible_some.mpr ⟨hp',hal⟩)
  obtain ⟨g,hg⟩ := Option.ne_none_iff_exists'.mp hd.2.1
  refine ⟨g,a,d,ha,hd,?_,hg⟩
  intro t ht ht'
  exact Classical.byContradiction fun hn =>
    (not_lt_of_ge (S.min'_le t (mem_filter.mpr ⟨mem_univ _,ht.trans ha,hn⟩))) ht'

theorem Second.unique (h : Second P b g) (h' : Second P b g') : g = g' := by
  obtain ⟨i,j,hi,hij,hf,hg⟩ := h
  obtain ⟨i',j',hi',hij',hf',hg'⟩ := h'
  have he : i = i' := le_antisymm
    (le_of_not_gt fun h => hij'.1 (hf _ (hi'.trans hi.symm) h))
    (le_of_not_gt fun h => hij.1 (hf' _ (hi.trans hi'.symm) h))
  subst i'
  obtain rfl := hij.unique hij'
  exact Option.some.inj (hg.symm.trans hg')

theorem Second.version [NeZero m] (h : Second P b g) : version P b = g := by
  have hh : ∃ g, Second P b g := ⟨_,h⟩
  exact (dif_pos hh).trans (hh.choose_spec.unique h)

theorem second_version [NeZero m] (h : multi P b) : Second P b (version P b) := by
  obtain ⟨g,hg⟩ := exists_second h
  rwa [hg.version]

theorem Agrees.version [NeZero m] (h : Agrees P R b) (hp : multi P b) :
    version P b = version R b := by
  obtain ⟨i,j,hi,ha,hf,hg⟩ := second_version hp
  have h' : Agrees P R (block i) := hi.symm ▸ h
  have he : Second R b (ShortRecords.version P b) :=
    ⟨i,j,hi,h'.adj ha,h'.first hf,(h _ (ha.2.2.1.symm.trans hi)).symm.trans hg⟩
  exact he.version.symm

theorem Agrees.temp (h : Agrees P R b) : temp P b = temp R b := by
  simp only [ShortRecords.temp, multi_congr (fun _ hi => h.visible hi), h.terminal]

theorem second_recover [NeZero m] (h : multi P b) :
    version P b = (stored P b).getD (((temp P b).map Prod.snd).getD 0) := by
  obtain ⟨i,j,hi,ha,hf,hg⟩ := second_version h
  obtain ⟨h₁,h₂,he,hij,hm⟩ := ha
  by_cases hl : later P j
  · have hs : Second (visible P) b (version P b) := by
      refine ⟨i,j,hi,⟨?_,?_,he,hij,?_⟩,?_,(visible_eq hl).trans hg⟩
      · exact visible_some.mpr ⟨h₁,later_of_lt hij he h₂⟩
      · rwa [visible_eq hl]
      · intro a ha ha'
        simp [visible,hm a ha ha']
      · intro a ha ha'
        simp [visible,hf a ha ha']
    simp [stored,hs.multi,hs.version]
  · have hs : ¬ multi (visible P) b := by
      rintro ⟨a,hab,he'⟩
      obtain ⟨hp,t,ht,hat,ht'⟩ := visible_some.mp he'
      have hi' : i ≤ a := le_of_not_gt fun hlt =>
        (visible_some.mp hp).1 (hf _ (hab.trans hi.symm) hlt)
      have htj : j ≤ t := le_of_not_gt fun hlt =>
        (visible_some.mp ht').1 (hm _ (hi'.trans_lt hat) hlt)
      obtain ⟨s,hs,hts,hps⟩ := (visible_some.mp ht').2
      exact hl ⟨s,hs.trans (ht.trans (hab.trans (hi.symm.trans he))),htj.trans_lt hts,hps⟩
    have hh : Last P b (j,version P b) := ⟨he.symm.trans hi,hg,hl⟩
    simp [stored,hs,temp,h,terminal_some.mpr hh]

end ShortRecords
