import NearQuadraticTeaching.Basic

/-!
# Padding with free coordinates and transport to `Fin n`

Taking the product of a class with a full cube on `e` new coordinates adds `e` to the VC dimension
and to every teaching dimension; relabelling the coordinates by `Fin n` changes nothing.
-/

open Finset

namespace NQT

/-! ### Relabelling the coordinates along an equivalence -/

section Relabel

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Relabel the coordinates of a class along an equivalence. -/
def relabel (f : α ≃ β) (𝒞 : Finset (Finset α)) : Finset (Finset β) :=
  𝒞.map f.finsetCongr.toEmbedding

omit [DecidableEq α] [DecidableEq β] in
theorem map_mem_relabel {f : α ≃ β} {𝒞 : Finset (Finset α)} {x : Finset α} :
    x.map f.toEmbedding ∈ relabel f 𝒞 ↔ x ∈ 𝒞 := by
  rw [← Equiv.finsetCongr_apply]
  exact mem_map' _

omit [DecidableEq α] [DecidableEq β] in
theorem exists_of_mem_relabel {f : α ≃ β} {𝒞 : Finset (Finset α)} {y : Finset β}
    (hy : y ∈ relabel f 𝒞) : ∃ x ∈ 𝒞, x.map f.toEmbedding = y := by
  obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
  exact ⟨x, hx, rfl⟩

omit [DecidableEq α] [DecidableEq β] in
theorem map_symm_map (f : α ≃ β) (t : Finset β) :
    (t.map f.symm.toEmbedding).map f.toEmbedding = t := by
  ext a
  simp [mem_map_equiv]

theorem shatters_relabel (f : α ≃ β) (𝒞 : Finset (Finset α)) (s : Finset α) :
    (relabel f 𝒞).Shatters (s.map f.toEmbedding) ↔ 𝒞.Shatters s := by
  constructor
  · intro h t ht
    obtain ⟨u, hu, hsu⟩ := h (map_subset_map.2 ht)
    obtain ⟨v, hv, rfl⟩ := exists_of_mem_relabel hu
    refine ⟨v, hv, ?_⟩
    rw [← map_inter] at hsu
    exact map_inj.1 hsu
  · intro h t ht
    have ht' : t.map f.symm.toEmbedding ⊆ s := by
      rw [← map_subset_map (f := f.toEmbedding), map_symm_map]
      exact ht
    obtain ⟨u, hu, hsu⟩ := h ht'
    refine ⟨u.map f.toEmbedding, map_mem_relabel.2 hu, ?_⟩
    rw [← map_inter, hsu, map_symm_map]

theorem vcDim_relabel (f : α ≃ β) (𝒞 : Finset (Finset α)) :
    (relabel f 𝒞).vcDim = 𝒞.vcDim := by
  apply le_antisymm
  · refine Finset.sup_le fun S hS => ?_
    rw [mem_shatterer, ← map_symm_map f S, shatters_relabel] at hS
    simpa using hS.card_le_vcDim
  · refine Finset.sup_le fun S hS => ?_
    rw [mem_shatterer, ← shatters_relabel f] at hS
    simpa using hS.card_le_vcDim

theorem isTeachingSet_relabel (f : α ≃ β) (𝒞 : Finset (Finset α)) (x S : Finset α) :
    IsTeachingSet (relabel f 𝒞) (x.map f.toEmbedding) (S.map f.toEmbedding) ↔
      IsTeachingSet 𝒞 x S := by
  constructor
  · intro h y hy hyS
    have := h _ (map_mem_relabel.2 hy) (by rw [← map_inter, ← map_inter, hyS])
    exact map_inj.1 this
  · intro h y hy hyS
    obtain ⟨v, hv, rfl⟩ := exists_of_mem_relabel hy
    rw [← map_inter, ← map_inter, map_inj] at hyS
    rw [h v hv hyS]

theorem teachingDim_relabel (f : α ≃ β) (𝒞 : Finset (Finset α)) (x : Finset α) :
    teachingDim (relabel f 𝒞) (x.map f.toEmbedding) = teachingDim 𝒞 x := by
  unfold teachingDim
  congr 1
  ext n
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [← map_symm_map f S, isTeachingSet_relabel] at hS
    exact ⟨_, hS, card_map _⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨_, (isTeachingSet_relabel f 𝒞 x S).2 hS, card_map _⟩

end Relabel

/-! ### Padding with free coordinates -/

section Pad

variable {α : Type*} [Fintype α] [DecidableEq α] {β : Type*} [Fintype β] [DecidableEq β]

/-- The class `𝒞` padded with free coordinates indexed by `β`: all `z ⊆ α ⊕ β` whose `α`-part
lies in `𝒞`. -/
def pad (𝒞 : Finset (Finset α)) (β : Type*) [Fintype β] [DecidableEq β] :
    Finset (Finset (α ⊕ β)) :=
  univ.filter fun z => z.toLeft ∈ 𝒞

@[simp] theorem mem_pad {𝒞 : Finset (Finset α)} {z : Finset (α ⊕ β)} :
    z ∈ pad 𝒞 β ↔ z.toLeft ∈ 𝒞 := by
  simp [pad]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem sum_ext {z w : Finset (α ⊕ β)} (h₁ : z.toLeft = w.toLeft) (h₂ : z.toRight = w.toRight) :
    z = w := by
  rw [← toLeft_disjSum_toRight (u := z), ← toLeft_disjSum_toRight (u := w), h₁, h₂]

theorem vcDim_pad {𝒞 : Finset (Finset α)} (h𝒞 : 𝒞.Nonempty) :
    (pad 𝒞 β).vcDim = 𝒞.vcDim + Fintype.card β := by
  apply le_antisymm
  · refine Finset.sup_le fun S hS => ?_
    rw [mem_shatterer] at hS
    have hL : 𝒞.Shatters S.toLeft := by
      intro t ht
      have hsub : t.disjSum (∅ : Finset β) ⊆ S := by
        rw [disjSum_subset]
        exact ⟨ht, empty_subset _⟩
      obtain ⟨u, hu, hSu⟩ := hS hsub
      refine ⟨u.toLeft, mem_pad.1 hu, ?_⟩
      rw [← toLeft_inter, hSu, toLeft_disjSum]
    calc #S = #S.toLeft + #S.toRight := card_toLeft_add_card_toRight.symm
      _ ≤ 𝒞.vcDim + Fintype.card β := add_le_add hL.card_le_vcDim (card_le_univ _)
  · obtain ⟨S₁, hS₁, hc⟩ := exists_mem_eq_sup 𝒞.shatterer ⟨∅, by simpa using h𝒞⟩ card
    rw [mem_shatterer] at hS₁
    have hS : (pad 𝒞 β).Shatters (S₁.disjSum univ) := by
      intro t ht
      rw [subset_disjSum] at ht
      obtain ⟨u, hu, hSu⟩ := hS₁ ht.1
      refine ⟨u.disjSum t.toRight, by simpa using hu, ?_⟩
      apply sum_ext
      · rw [toLeft_inter, toLeft_disjSum, toLeft_disjSum, hSu]
      · rw [toRight_inter, toRight_disjSum, toRight_disjSum, univ_inter]
    calc 𝒞.vcDim + Fintype.card β = #(S₁.disjSum (univ : Finset β)) := by
          rw [card_disjSum, card_univ]
          unfold vcDim
          rw [hc]
      _ ≤ _ := hS.card_le_vcDim

omit [Fintype β] [DecidableEq β] in
theorem exists_isTeachingSet_card_eq (𝒞 : Finset (Finset α)) (x : Finset α) :
    ∃ S, IsTeachingSet 𝒞 x S ∧ S.card = teachingDim 𝒞 x := by
  have hne : {n | ∃ S : Finset α, IsTeachingSet 𝒞 x S ∧ S.card = n}.Nonempty :=
    ⟨_, univ, fun y _ h => by simpa using h, rfl⟩
  exact Nat.sInf_mem hne

theorem teachingDim_pad {𝒞 : Finset (Finset α)} {z : Finset (α ⊕ β)} (hz : z ∈ pad 𝒞 β) :
    teachingDim (pad 𝒞 β) z = teachingDim 𝒞 z.toLeft + Fintype.card β := by
  obtain ⟨S₁, hS₁, hc⟩ := exists_isTeachingSet_card_eq 𝒞 z.toLeft
  apply teachingDim_eq
  · refine ⟨S₁.disjSum univ, ?_, ?_⟩
    · intro w hw h
      have hL := congrArg toLeft h
      have hR := congrArg toRight h
      simp only [toLeft_inter, toRight_inter, toLeft_disjSum, toRight_disjSum, inter_univ]
        at hL hR
      exact sum_ext (hS₁ _ (mem_pad.1 hw) hL) hR
    · rw [card_disjSum, card_univ, hc]
  · intro S hS
    have hL : IsTeachingSet 𝒞 z.toLeft S.toLeft := by
      intro x' hx' h
      have hw : x'.disjSum z.toRight ∈ pad 𝒞 β := by simpa using hx'
      have key := hS _ hw (sum_ext (by simp [toLeft_inter, h]) (by simp [toRight_inter]))
      have := congrArg toLeft key
      simpa using this
    have hR : S.toRight = univ := by
      by_contra hne
      obtain ⟨j, hj⟩ : ∃ j, j ∉ S.toRight := by
        by_contra hall
        push Not at hall
        exact hne (eq_univ_of_forall hall)
      have hw : z.toLeft.disjSum (symmDiff z.toRight {j}) ∈ pad 𝒞 β := by simpa using hz
      have key := hS _ hw (sum_ext (by simp [toLeft_inter]) (by
        rw [toRight_inter, toRight_inter, toRight_disjSum]
        ext k
        by_cases hk : k = j
        · subst hk
          simp [hj]
        · simp [mem_symmDiff, hk]))
      have h2 := congrArg toRight key
      rw [toRight_disjSum] at h2
      have h3 : j ∈ symmDiff z.toRight {j} ↔ j ∈ z.toRight := by rw [h2]
      simp [mem_symmDiff] at h3
    calc teachingDim 𝒞 z.toLeft + Fintype.card β ≤ #S.toLeft + #S.toRight :=
          add_le_add (teachingDim_le hL) (by rw [hR, card_univ])
      _ = #S := card_toLeft_add_card_toRight

end Pad

/-- The packaging step of Section 5: from a class on a finite type in which every concept has
teaching dimension `r`, we get a class on some `Fin n` whose VC dimension went up by `e` and in
which every concept has teaching dimension `r + e`. -/
theorem exists_fin_class {α : Type} [Fintype α] [DecidableEq α] (𝒞 : Finset (Finset α))
    (h𝒞 : 𝒞.Nonempty) (r e : ℕ) (hr : ∀ x ∈ 𝒞, teachingDim 𝒞 x = r) :
    ∃ (n : ℕ) (𝒟 : Finset (Finset (Fin n))), 𝒟.Nonempty ∧ 𝒟.vcDim = 𝒞.vcDim + e ∧
      ∀ x ∈ 𝒟, teachingDim 𝒟 x = r + e := by
  refine ⟨Fintype.card (α ⊕ Fin e),
    relabel (Fintype.equivFin (α ⊕ Fin e)) (pad 𝒞 (Fin e)), ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := h𝒞
    refine ⟨_, map_mem_relabel.2 (mem_pad.2 (?_ : (x.disjSum ∅).toLeft ∈ 𝒞))⟩
    rw [toLeft_disjSum]
    exact hx
  · rw [vcDim_relabel, vcDim_pad h𝒞, Fintype.card_fin]
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := exists_of_mem_relabel hy
    rw [teachingDim_relabel, teachingDim_pad hz, Fintype.card_fin, hr _ (mem_pad.1 hz)]

end NQT
