import Mathlib

noncomputable section

open Finset
open scoped Classical

namespace ShortRecords.Polynomial

open Module

variable {K V J : Type} [Field K] [AddCommGroup V] [Module K V]

/-- A nonzero diagonal and zeros outside the inclusion order suffice. -/
theorem triangular (A : Finset (Finset J)) (v : A → V) (p : A → V →ₗ[K] K)
    (diag : ∀ i, p i (v i) ≠ 0)
    (off : ∀ i j, ¬ j.val ⊆ i.val → p i (v j) = 0) : LinearIndependent K v := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hi
  let S := univ.filter (fun j => c j ≠ 0)
  obtain ⟨j,hj,hmin⟩ := exists_min_image S (fun j => #j.val)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have he := congrArg (p j) hc
  rw [map_sum,map_zero,sum_eq_single_of_mem j (mem_univ _)] at he
  · rw [map_smul,smul_eq_mul] at he
    exact mul_ne_zero (mem_filter.mp hj).2 (diag j) he
  intro t ht hne
  by_cases hz : c t = 0
  · simp [hz]
  have hns : ¬ t.val ⊆ j.val := fun h =>
    hne (Subtype.ext (eq_of_subset_of_card_le h (hmin t (mem_filter.mpr ⟨ht,hz⟩))))
  rw [map_smul,off j t hns,smul_zero]

theorem rank_lower {I : Type} [Fintype I] {v : I → V} (hv : LinearIndependent K v)
    {W : Submodule K V} [Module.Finite K W] (h : ∀ i, v i ∈ W) :
    Fintype.card I ≤ finrank K W := by
  rw [← finrank_span_eq_card hv]
  exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr h))

theorem small_sets [Fintype J] (A : Finset (Finset J)) {t : ℕ} (h : ∀ s ∈ A, #s ≤ t) :
    #A ≤ (Fintype.card J + 1)^t := by
  have hex (s : A) : ∃ f : Fin t → Option J, ∀ j, j ∈ s.val ↔ ∃ i, f i = some j := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card s.val ≤ Fintype.card (Fin t) by simpa using h _ s.property)
    let f (i : Fin t) : Option J :=
      if hi : ∃ x, e x = i then some hi.choose.val else none
    refine ⟨f,fun j => ?_⟩
    constructor
    · intro hj
      let x : s.val := ⟨j,hj⟩
      have hx : ∃ y, e y = e x := ⟨x,rfl⟩
      exact ⟨e x, by rw [show f (e x) = some hx.choose.val from dif_pos hx,
        e.injective hx.choose_spec]⟩
    rintro ⟨i,hi⟩
    unfold f at hi
    split at hi
    next ht =>
      rw [← Option.some.inj hi]
      exact ht.choose.property
    contradiction
  choose e he using hex
  have hinj : Function.Injective e := by
    intro s t hst
    apply Subtype.ext
    ext j
    rw [he s, he t,hst]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective e hinj

end ShortRecords.Polynomial

end
