import GraphTeaching.Basic
import GraphTeaching.Blocks

/-!
# Uniform individual costs, multiplicities and stable predictions
-/

open Finset NQT
open MutualTests (nctd NonClashing StableOnFull)

namespace GraphTeaching

variable {α : Type*} [DecidableEq α] {C : Finset (Finset α)} {r : ℕ}

theorem uniform_dimensions [Fintype α] (hne : C.Nonempty)
    (hu : ∀ x ∈ C, teachingDim C x = r) : t C = r ∧ rtd C = r ∧ td C = r := by
  obtain ⟨x, hx, ht⟩ := exists_t hne
  have he : t C = r := ht.symm.trans (hu x hx)
  refine ⟨he, le_antisymm ?_ (he.symm.le.trans (le_rtd Subset.rfl)),
    le_antisymm (Finset.sup_le fun y hy => (hu y hy).le) ((hu x hx).symm.le.trans (le_td hx))⟩
  apply Finset.sup_le
  intro B hB
  rcases B.eq_empty_or_nonempty with hb | ⟨z, hz⟩
  · simp [hb]
  have hsub := mem_powerset.1 hB
  obtain ⟨S, hs, hc⟩ := exists_isTeachingSet_card_eq C z
  have ht : IsTeachingSet B z S := fun y hy => hs y (hsub hy)
  exact (t_le hz).trans ((teachingDim_le ht).trans (hc.trans (hu z (hsub hz))).le)

theorem nctd_lower [Fintype α] :
    r ≤ nctd C ↔ ∀ tests : C → Finset α, NonClashing tests → r = 0 ∨ ∃ x, r ≤ #(tests x) := by
  constructor
  · intro h tests ht
    by_cases hz : r = 0
    · exact .inl hz
    right
    by_contra! hsmall
    have hu : nctd C ≤ r - 1 :=
      Nat.sInf_le ⟨tests, ht, fun x => Nat.le_sub_one_of_lt (hsmall x)⟩
    omega
  · intro h
    let tests (_ : C) := (univ : Finset α)
    have ht : NonClashing tests := by
      intro x y he hxy
      exact he (Subtype.ext (by simpa [tests] using hxy))
    have hex : {s | ∃ D : C → Finset α, NonClashing D ∧ ∀ x, #(D x) ≤ s}.Nonempty :=
      ⟨Fintype.card α, tests, ht, fun _ => card_le_univ _⟩
    obtain ⟨D, hD, hh⟩ := Nat.sInf_mem hex
    rcases h D hD with hz | ⟨x, hx⟩
    · exact hz.le.trans (Nat.zero_le _)
    · exact hx.trans (hh x)

theorem stable_cost [Fintype α] (hne : C.Nonempty)
    {tests : C → Finset α} {out : Finset α → Finset α → Finset α}
    (hs : StableOnFull tests out) : ∃ x, nctd C ≤ #(tests x) := by
  rcases nctd_lower.1 le_rfl tests hs.nonClashing with hz | h
  · obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, hx⟩, hz.le.trans (Nat.zero_le _)⟩
  exact h

def extensions (C : Finset (Finset α)) (S W : Finset α) :=
  C.filter fun x => x ∩ S = W

theorem mem_extensions {S W x : Finset α} :
    x ∈ extensions C S W ↔ x ∈ C ∧ x ∩ S = W := mem_filter

private theorem restrict_extensions {S D W x : Finset α} (hs : S ⊆ D)
    (hx : x ∈ extensions C S W) : extensions C D (x ∩ D) ⊆ extensions C S W := by
  intro y hy
  obtain ⟨hy, he⟩ := mem_extensions.1 hy
  apply mem_extensions.2
  refine ⟨hy, ?_⟩
  rw [← (mem_extensions.1 hx).2]
  simpa only [inter_assoc, inter_eq_right.2 hs] using congrArg (· ∩ S) he

private theorem extensions_pow (hu : ∀ x ∈ C, r ≤ teachingDim C x) :
    ∀ n : ℕ, ∀ S W, n + #S ≤ r → (extensions C S W).Nonempty →
      2 ^ n ≤ #(extensions C S W) := by
  intro n
  induction n with
  | zero =>
    intro S W hr h
    exact (pow_zero _).le.trans h.card_pos
  | succ n ih =>
    intro S W hr h
    obtain ⟨x, hx⟩ := h
    obtain ⟨hc, he⟩ := mem_extensions.1 hx
    have hn : ¬ IsTeachingSet C x S := fun ht => by
      have := (hu x hc).trans (teachingDim_le ht)
      omega
    unfold IsTeachingSet at hn
    push Not at hn
    obtain ⟨y, hy, hi, hne⟩ := hn
    obtain ⟨i, hdiff⟩ : ∃ i, ¬ (i ∈ y ↔ i ∈ x) := not_forall.1 (mt Finset.ext hne)
    let D := insert i S
    have hD : n + #D ≤ r := by
      have := card_insert_le i S
      unfold D
      omega
    have hs : S ⊆ D := subset_insert i S
    have hy' : y ∈ extensions C S W := mem_extensions.2 ⟨hy, hi.trans he⟩
    have hd : Disjoint (extensions C D (x ∩ D)) (extensions C D (y ∩ D)) := by
      rw [disjoint_left]
      intro z hx hy
      have he := (mem_extensions.1 hy).2.symm.trans (mem_extensions.1 hx).2
      apply hdiff
      simpa [D] using Finset.ext_iff.1 he i
    have hl := ih D (x ∩ D) hD ⟨x, mem_extensions.2 ⟨hc, rfl⟩⟩
    have hr' := ih D (y ∩ D) hD ⟨y, mem_extensions.2 ⟨hy, rfl⟩⟩
    have hsum := card_le_card (union_subset (restrict_extensions hs hx) (restrict_extensions hs hy'))
    rw [card_union_of_disjoint hd] at hsum
    rw [pow_succ, Nat.mul_two]
    exact (Nat.add_le_add hl hr').trans hsum

theorem multiplicity (hu : ∀ x ∈ C, r ≤ teachingDim C x) {S W : Finset α}
    (hne : (extensions C S W).Nonempty) : 2 ^ (r - #S) ≤ #(extensions C S W) := by
  by_cases hs : #S ≤ r
  · exact extensions_pow hu _ _ _ (by omega) hne
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge hs), pow_zero]
  exact hne.card_pos

theorem missing_pattern {S : Finset α} (hs : C.vcDim < #S) :
    ∃ W ⊆ S, extensions C S W = ∅ := by
  by_contra! hn
  have hsh : C.Shatters S := by
    intro W hw
    obtain ⟨x, hx⟩ := hn W hw
    obtain ⟨hx, he⟩ := mem_extensions.1 hx
    exact ⟨x, hx, by rw [inter_comm, he]⟩
  exact hs.not_ge hsh.card_le_vcDim

variable {k m h : ℕ} [NeZero m] {T : Finset (Rec k m)}

theorem exact_dimensions (σ : Layout) (hT : IsRecTree T) (hE : Extension T) (hk : h ≤ k) :
    nctd (cls σ T h) = h + 1 ∧ t (cls σ T h) = h + 1 ∧
    rtd (cls σ T h) = h + 1 ∧ td (cls σ T h) = h + 1 ∧
    ∀ x ∈ cls σ T h, teachingDim (cls σ T h) x = h + 1 ∧
      ∃ S ⊆ x, #S = h + 1 ∧ IsTeachingSet (cls σ T h) x S := by
  have hi := fun x (hx : x ∈ cls σ T h) => individual hT (extension_iff.1 hE) hk hx
  obtain ⟨ht, hr, hd⟩ := uniform_dimensions (cls_nonempty σ T h) fun x hx => (hi x hx).1
  exact ⟨nctd_eq σ hT (extension_iff.1 hE) hk, ht, hr, hd, hi⟩

end GraphTeaching
