import MutualTests.Silent
import TeachingOrders.Padding

/-!
# Padding without losing cliques

At a row with fewer than `r + 1` tests, either fewer than `r` are on
the old class, or the one-hot factor is completely untested. In each
fiber of the latter kind, all selected rows form a clique.
-/

open Finset NQT
open TeachingOrders (tally tally_mono tally_union tally_prod tally_prod' tally_subtype
  boundSum oneHot oneHot_inj mem_oneHot mem_oneHot_mk vcDim_oneHot teaching_oneHot_fibers)

namespace MutualTests

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {B E r t : ℕ}
    {C : Finset (Finset α)}

theorem Forces.add_one [Fintype α] (h : Forces C t r B E) (hB : 2 ≤ B) :
    Forces (oneHot C B) t (r + 1) B (E + t) := by
  classical
  have : Nontrivial (Fin B) := Fintype.one_lt_card_iff_nontrivial.1 (by
    rw [Fintype.card_fin]
    exact hB)
  constructor
  · obtain ⟨x, hx⟩ := h.nonempty
    exact ⟨_, mem_oneHot_mk hx (⟨0, by omega⟩ : Fin B)⟩
  · intro z hz
    obtain ⟨x, hx, b, rfl⟩ := mem_oneHot.1 hz
    obtain ⟨c, hc⟩ := exists_ne b
    exact teaching_oneHot_fibers (h.full _ hx) (h.full _ hx) Subset.rfl
      (fun _ hy => mem_oneHot_mk hy b) ⟨c, hc, mem_oneHot_mk hx c⟩
  intro tests S hs hshort hfree
  let f (x : C × Fin B) := x.1.val.disjSum {x.2}
  have hf : Function.Injective f := oneHot_inj
  let L (x : C × Fin B) := f x ∈ S ∧ (tests (f x)).toLeft.card < r
  let R (x : C × Fin B) := f x ∈ S ∧ (tests (f x)).toRight = ∅
  have hL : B * tally L ≤ Fintype.card (Fin B) * (E * C.card) := by
    rw [tally_prod']
    apply boundSum
    intro b
    let embed (x : Finset α) := x.disjSum {b}
    let P (x : Finset α) := embed x ∈ S ∧ (tests (embed x)).toLeft.card < r
    let T (x : Finset α) := (tests (embed x)).toLeft
    have hi : Function.Injective embed := fun _ _ he => by
      simpa only [embed, toLeft_disjSum] using congrArg toLeft he
    change B * tally (fun x : C => P x.val) ≤ E * C.card
    rw [tally_subtype C P]
    refine h.small T _ (filter_subset _ _) (fun _ hx => (mem_filter.1 hx).2.2) ?_
    intro ht
    apply hfree
    refine ht.map embed hi (fun _ hx => (mem_filter.1 hx).2.1) ?_
    intro x y _ _ he
    apply sum_ext
    · simpa only [embed, T, Agrees, toLeft_inter, toLeft_disjSum] using he
    · simp [embed, toRight_inter]
  have hR : tally R ≤ C.card * t := by
    rw [tally_prod]
    have hb (x : C) : tally (fun b => R (x, b)) ≤ t := by
      let g (b : Fin B) := f (x, b)
      have hi : Function.Injective g := fun _ _ he => congrArg Prod.snd (hf he)
      by_contra! hlarge
      have ht : Clique t (fun b c => Agrees tests (g b) (g c)) (fun b => R (x, b)) := by
        apply clique_of_large hlarge
        intro b c hb _ _
        apply sum_ext
        · simp [g, f, toLeft_inter]
        · have he : (tests (g b)).toRight = ∅ := hb.2
          rw [toRight_inter, toRight_inter, he, inter_empty, inter_empty]
      exact hfree (ht.map g hi (fun _ hb => hb.1) (fun _ _ _ _ he => he))
    simpa only [sum_const, card_univ, Fintype.card_coe, smul_eq_mul] using
      sum_le_sum (s := univ) (fun x _ => hb x)
  have hu : tally (fun x => f x ∈ S) ≤ tally L + tally R := by
    refine le_trans (tally_mono ?_) (tally_union L R)
    intro x hx
    by_cases hl : (tests (f x)).toLeft.card < r
    · exact Or.inl ⟨hx, hl⟩
    refine Or.inr ⟨hx, card_eq_zero.1 ?_⟩
    have := hshort _ hx
    have he := card_toLeft_add_card_toRight (u := tests (f x))
    omega
  have hc : #(oneHot C B) = C.card * B := by
    rw [oneHot, card_image_of_injective _ hf, card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_fin]
  rw [hc, ← tally_preimage hf hs]
  rw [Fintype.card_fin] at hL
  refine (Nat.mul_le_mul_left _ hu).trans ?_
  rw [mul_add]
  exact (add_le_add hL (Nat.mul_le_mul_left B hR)).trans (by ring_nf; exact le_rfl)

theorem Forces.transport (h : Forces C t r B E) (f : α ≃ β) : Forces (relabel f C) t r B E := by
  constructor
  · obtain ⟨x, hx⟩ := h.nonempty
    exact ⟨_, map_mem_relabel.2 hx⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := exists_of_mem_relabel hy
    rw [teachingDim_relabel, h.full _ hx]
  intro tests S hs hshort hfree
  let D := relabel f.symm S
  let T (x : Finset α) := (tests (x.map f.toEmbedding)).map f.symm.toEmbedding
  have hp (x) (hx : x ∈ D) : x.map f.toEmbedding ∈ S := by
    obtain ⟨y, hy, rfl⟩ := exists_of_mem_relabel hx
    rwa [map_symm_map]
  have hd : D ⊆ C := fun _ hx => map_mem_relabel.1 (hs (hp _ hx))
  have ht (x) (hx : x ∈ D) : (T x).card < r := by
    unfold T
    rw [card_map]
    exact hshort _ (hp _ hx)
  have hn : ¬ Clique t (Agrees T) (fun x => x ∈ D) := by
    intro hcl
    apply hfree
    refine hcl.map (Finset.map f.toEmbedding) (fun _ _ he => map_inj.1 he) hp ?_
    intro x y _ _ he
    have eq := congrArg (Finset.map f.toEmbedding) he
    simpa only [Agrees, T, map_inter, map_symm_map] using eq
  have hu := h.small T D hd ht hn
  simpa only [D, relabel, card_map] using hu

theorem Forces.pad [Fintype α] (h : ∀ t, Forces C t r B (t * E)) (hB : 2 ≤ B) (s : ℕ) :
    ∃ (n : ℕ) (D : Finset (Finset (Fin n))),
      D.vcDim = C.vcDim + s ∧ ∀ t, Forces D t (r + s) B (t * (E + s)) := by
  induction s with
  | zero =>
    let f := Fintype.equivFin α
    exact ⟨Fintype.card α, relabel f C, vcDim_relabel f C, fun t => (h t).transport f⟩
  | succ s ih =>
    obtain ⟨n, D, hvc, hD⟩ := ih
    let f := Fintype.equivFin (Fin n ⊕ Fin B)
    refine ⟨_, relabel f (oneHot D B), ?_, ?_⟩
    · rw [vcDim_relabel, vcDim_oneHot (hD 0).nonempty hB, hvc]
      omega
    · intro t
      rw [← add_assoc, ← add_assoc E, Nat.mul_add t (E + s) 1, mul_one]
      exact ((hD t).add_one hB).transport f

end MutualTests
