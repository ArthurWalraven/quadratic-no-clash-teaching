import GraphTeaching.Witness
import MutualTests.Nonclashing

/-!
# Positive teaching, distinctness and the exact no-clash dimension
-/

open Finset NQT
open MutualTests (NonClashing nctd teaching_assignment)

namespace GraphTeaching

variable {σ : Layout} {k m h : ℕ} [NeZero m] {T : Finset (Rec k m)}

/-- Every row of `Y_h` has an all-positive teaching set with at most `h + 1` examples. -/
theorem exists_pos_teaching {T : Finset (Rec k m)} (hT : IsRecTree T) :
    ∀ (h : ℕ), h ≤ k → ∀ r : Pt σ m h,
      ∃ S : Finset (Pt σ m h), S.card ≤ h + 1 ∧ S.Nonempty ∧ (∀ c ∈ S, recd σ T h r c ≠ none) ∧
        ∀ r' : Pt σ m h, (∀ c ∈ S, recd σ T h r' c ≠ none) → r' = r := by
  intro h
  induction h with
  | zero =>
    intro _ r
    refine ⟨{r}, by simp, singleton_nonempty r, ?_, ?_⟩
    · intro c hc
      rw [mem_singleton] at hc
      subst hc
      rw [recd_zero_self]
      simp
    · intro r' hr'
      have := hr' r (mem_singleton_self r)
      have e : r' = r := by
        by_contra hne
        exact this (recd_zero_of_ne T hne)
      rw [e]
  | succ h ih =>
    intro hk r
    obtain ⟨v, y, rfl⟩ := exists_ptMk r
    let g₀ : Fin m := 0
    obtain ⟨S₀, hcard, hne, hpos, hteach⟩ := ih (Nat.le_of_succ_le hk) y
    obtain ⟨z, hz⟩ := exists_other y
    obtain ⟨w, _, hl⟩ := exists_neighbor v (z, g₀)
    refine ⟨insert (ptMk w z) (S₀.image fun c => ptMk v c), ?_,
      insert_nonempty _ _, ?_, ?_⟩
    · have h1 := card_insert_le (ptMk w z)
        (S₀.image fun c => ptMk v c)
      have h2 : (S₀.image fun c => ptMk v c).card ≤ S₀.card := card_image_le
      omega
    · intro p hp
      rw [mem_insert, mem_image] at hp
      rcases hp with rfl | ⟨c, hc, rfl⟩
      · rw [recd_mk_copy y z hl]
        exact copy_nonempty hT hk z g₀
      · rw [recd_mk_self]
        exact hpos c hc
    · intro r' hr'
      obtain ⟨v', y', rfl⟩ := exists_ptMk r'
      obtain ⟨c₀, hc₀⟩ := hne
      have h1 := hr' (ptMk v c₀) (mem_insert_of_mem (mem_image_of_mem _ hc₀))
      have h2 := hr' (ptMk w z) (mem_insert_self _ _)
      have hv : v = v' := by
        by_contra hn
        have hw : w = v' := by
          by_contra hw
          have hempty : color v w = none :=
            (graph σ m h).triangle (color_of_recd hn h1) (color_of_recd hw h2)
          exact (by rw [hl] at hempty; cases hempty)
        subst v'
        apply hz
        apply hteach
        intro c hc
        have hcopy := hr' (ptMk v c) (mem_insert_of_mem (mem_image_of_mem _ hc))
        rw [recd_mk_copy y' c ((color_symm w v).trans hl)] at hcopy
        exact ne_none_of_ext_ne_none hcopy
      subst hv
      apply congrArg (ptMk v)
      apply hteach
      intro c hc
      have := hr' (ptMk v c) (mem_insert_of_mem (mem_image_of_mem _ hc))
      rwa [recd_mk_self] at this

theorem concept_inj {T : Finset (Rec k m)} (hT : IsRecTree T) {h : ℕ}
    (hk : h ≤ k) : Function.Injective (concept σ T h) := by
  intro r' r he
  obtain ⟨S, _, _, hpos, hteach⟩ := exists_pos_teaching hT h hk r
  apply hteach
  intro c hc
  rw [← mem_concept, he, mem_concept]
  exact hpos c hc

theorem cls_nonempty (σ : Layout) (T : Finset (Rec k m)) (h : ℕ) :
    (cls σ T h).Nonempty := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (Pt σ m h))
  exact ⟨_, mem_cls.2 ⟨x, rfl⟩⟩

theorem teaching_iff (hT : IsRecTree T) (hk : h ≤ k) (x : Pt σ m h) (S : Finset (Pt σ m h)) :
    IsTeachingSet (cls σ T h) (concept σ T h x) S ↔ Teaches T x S := by
  constructor
  · intro ht y ha
    apply concept_inj hT hk
    refine ht _ (mem_cls.2 ⟨y, rfl⟩) (inter_eq_inter_iff.2 fun c hc => ?_)
    rw [mem_concept, mem_concept]
    exact ha c hc
  · intro ht z hz he
    obtain ⟨y, rfl⟩ := mem_cls.1 hz
    refine congrArg (concept σ T h) (ht y fun c hc => ?_)
    rw [← mem_concept, ← mem_concept]
    exact inter_eq_inter_iff.1 he _ hc

theorem individual (hT : IsRecTree T) (hE : ExtHyp T) (hk : h ≤ k)
    {x : Finset (Pt σ m h)} (hx : x ∈ cls σ T h) :
    teachingDim (cls σ T h) x = h + 1 ∧
      ∃ S ⊆ x, #S = h + 1 ∧ IsTeachingSet (cls σ T h) x S := by
  obtain ⟨r, rfl⟩ := mem_cls.1 hx
  obtain ⟨S, hsize, _, hpos, hu⟩ := exists_pos_teaching hT h hk r
  have ht : IsTeachingSet (cls σ T h) (concept σ T h r) S :=
    (teaching_iff hT hk _ _).2 fun y ha => hu y fun c hc => (ha c hc).2 (hpos _ hc)
  have hlo (D) (hd : IsTeachingSet (cls σ T h) (concept σ T h r) D) : h + 1 ≤ #D :=
    ((teaching_iff hT hk _ _).1 hd |>.budget hT hE hk).card
  exact ⟨teachingDim_eq ⟨S, ht, hsize⟩ hlo, S, fun c hc => mem_concept.2 (hpos c hc),
    le_antisymm hsize (hlo S ht), ht⟩

noncomputable def row (T : Finset (Rec k m)) (x : Pt σ m h) : cls σ T h :=
  ⟨concept σ T h x, mem_cls.2 ⟨x, rfl⟩⟩

theorem witness (hT : IsRecTree T) (hE : ExtHyp T) (hk : h ≤ k)
    {tests : cls σ T h → Finset (Pt σ m h)} (hn : NonClashing tests) :
    ∃ r : Pt σ m h, Budget h r (tests (row T r)) := by
  apply NoClash.witness hT hE hk (tests := fun r => tests (row T r))
  intro x y hxy hyx
  apply concept_inj hT hk
  suffices row T x = row T y from congrArg Subtype.val this
  by_contra he
  apply hn _ _ he
  apply inter_eq_inter_iff.2
  intro c hc
  change c ∈ concept σ T h x ↔ c ∈ concept σ T h y
  rw [mem_concept, mem_concept]
  rcases mem_union.1 hc with hc | hc
  · exact (hxy c hc).symm
  · exact hyx c hc

theorem nctd_eq (σ : Layout) (hT : IsRecTree T) (hE : ExtHyp T) (hk : h ≤ k) :
    nctd (cls σ T h) = h + 1 := by
  let C := cls σ T h
  have hup : ∃ tests : C → Finset (Pt σ m h), NonClashing tests ∧ ∀ x, #(tests x) ≤ h + 1 :=
    teaching_assignment fun _ hx => (individual hT hE hk hx).1
  refine le_antisymm (Nat.sInf_le hup) ?_
  have hex : {n | ∃ tests : C → Finset (Pt σ m h), NonClashing tests ∧ ∀ x, #(tests x) ≤ n}.Nonempty :=
    ⟨h + 1, hup⟩
  obtain ⟨tests, hn, hh⟩ := Nat.sInf_mem hex
  obtain ⟨x, hx⟩ := witness hT hE hk hn
  exact hx.card.trans (hh (row T x))

end GraphTeaching
