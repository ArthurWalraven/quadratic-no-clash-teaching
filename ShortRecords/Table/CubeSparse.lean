import ShortRecords.Table.CubeSampling

/-!
# Sparsity of cube incidences

At the last index where two masks differ, their difference expresses that
direction using earlier directions and two prescribed values. This argument
allows arbitrary sets of values, including affinely dependent ones.
-/

open Finset
open scoped Classical

noncomputable section

namespace ShortRecords.Table

variable {K : Type} [Field K] {r b : ℕ}

def choices (Y : Finset K) (a : Fin r → K) (j : Fin r) : Finset K :=
  ((Y ×ˢ Y) ×ˢ ((Iio j).powerset ×ˢ (Iio j).powerset)).image fun w =>
    w.1.1 - w.1.2 - (∑ i ∈ w.2.1, a i) + ∑ i ∈ w.2.2, a i

def forced (Y : Finset K) (a : Fin r → K) : Finset (Fin r) :=
  univ.filter fun j => a j ∈ choices Y a j

lemma choices_card (Y : Finset K) (a : Fin r → K) (j : Fin r) :
    #(choices Y a j) ≤ Y.card^2 * (2^r)^2 := by
  refine card_image_le.trans ?_
  simp only [card_product, card_powerset, ← sq]
  have h : (Iio j).card ≤ r := by simp
  gcongr
  norm_num

lemma sum_split (a : Fin r → K) (U V : Finset (Fin r)) :
    (∑ i ∈ U, a i) = (∑ i ∈ U \ V, a i) + ∑ i ∈ U ∩ V, a i := by
  rw [← sum_union (disjoint_sdiff_inter U V), sdiff_union_inter]

lemma last_forced {Y : Finset K} {a : Fin r → K} {x : K} {U V : Finset (Fin r)}
    (hu : x + ∑ i ∈ U, a i ∈ Y) (hv : x + ∑ i ∈ V, a i ∈ Y)
    {j : Fin r} (hj : j ∈ U \ V)
    (huv : ∀ i ∈ U \ V, i ≤ j) (hvu : ∀ i ∈ V \ U, i ≤ j) :
    j ∈ forced Y a := by
  have h₁ : (U \ V).erase j ⊆ Iio j := by
    intro i hi
    obtain ⟨hne,hi'⟩ := mem_erase.mp hi
    exact mem_Iio.mpr (lt_of_le_of_ne (huv i hi') hne)
  have h₂ : V \ U ⊆ Iio j := by
    intro i hi
    exact mem_Iio.mpr (lt_of_le_of_ne (hvu i hi) fun e =>
      (mem_sdiff.mp hj).2 (e ▸ (mem_sdiff.mp hi).1))
  refine mem_filter.mpr ⟨mem_univ _, mem_image.mpr
    ⟨((_,_),((U \ V).erase j, V \ U)), mem_product.mpr ⟨mem_product.mpr ⟨hu,hv⟩,
      mem_product.mpr ⟨mem_powerset.mpr h₁, mem_powerset.mpr h₂⟩⟩, ?_⟩⟩
  dsimp
  rw [sum_split a U V, sum_split a V U, inter_comm V U, ← add_sum_erase _ a hj]
  abel

lemma masks_equal {Y : Finset K} {a : Fin r → K} {x : K} {U V : Finset (Fin r)}
    (hu : x + ∑ i ∈ U, a i ∈ Y) (hv : x + ∑ i ∈ V, a i ∈ Y)
    (he : U ∩ forced Y a = V ∩ forced Y a) : U = V := by
  let D := (U \ V) ∪ (V \ U)
  by_cases hd : D.Nonempty
  · let j := D.max' hd
    have hu' : ∀ i ∈ U \ V, i ≤ j := fun i hi => D.le_max' i (mem_union_left _ hi)
    have hv' : ∀ i ∈ V \ U, i ≤ j := fun i hi => D.le_max' i (mem_union_right _ hi)
    rcases mem_union.mp (D.max'_mem hd) with hj|hj
    · have h : j ∈ U ∩ forced Y a :=
        mem_inter.mpr ⟨(mem_sdiff.mp hj).1,last_forced hu hv hj hu' hv'⟩
      rw [he] at h
      exact False.elim ((mem_sdiff.mp hj).2 (mem_inter.mp h).1)
    · have h : j ∈ V ∩ forced Y a :=
        mem_inter.mpr ⟨(mem_sdiff.mp hj).1,last_forced hv hu hj hv' hu'⟩
      rw [← he] at h
      exact False.elim ((mem_sdiff.mp hj).2 (mem_inter.mp h).1)
  ext i
  exact ⟨fun hi => by_contra fun hn => hd ⟨i,mem_union_left _ (mem_sdiff.mpr ⟨hi,hn⟩)⟩,
    fun hi => by_contra fun hn => hd ⟨i,mem_union_right _ (mem_sdiff.mpr ⟨hi,hn⟩)⟩⟩

lemma forced_many {Y : Finset K} {a : Cube K r} (hc : Y ⊆ cube a) :
    Y.card ≤ 2 ^ (forced Y a.2).card := by
  have h : ∀ y ∈ Y, ∃ U : Finset (Fin r), a.1 + (∑ i ∈ U, a.2 i) = y := by
    intro y hy
    obtain ⟨U,_,he⟩ := mem_image.mp (hc hy)
    exact ⟨U,he⟩
  choose! f hf using h
  rw [← card_powerset]
  refine card_le_card_of_injOn (fun y => f y ∩ forced Y a.2)
    (fun _ _ => mem_powerset.mpr inter_subset_right) ?_
  intro y hy z hz he
  have hu : a.1 + (∑ i ∈ f y, a.2 i) ∈ Y := (hf y hy).symm ▸ hy
  have hv : a.1 + (∑ i ∈ f z, a.2 i) ∈ Y := (hf z hz).symm ▸ hz
  have he' := masks_equal hu hv he
  exact (hf y hy).symm.trans (by rw [he', hf z hz])

lemma choices_update (Y : Finset K) (a : Fin r → K) {i j : Fin r}
    (h : i ≤ j) (x : K) :
    choices Y (Function.update a j x) i = choices Y a i := by
  unfold choices
  apply image_congr
  intro w hw
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_product.mp hw).2
  have aux {U : Finset (Fin r)} (hu : U ∈ (Iio i).powerset) : j ∉ U :=
    fun hj => (not_lt.mpr h) (mem_Iio.mp (mem_powerset.mp hu hj))
  dsimp
  rw [sum_update_outside (aux h₁), sum_update_outside (aux h₂)]

variable [Fintype K]

lemma pr_forced_step (Y : Finset K) (U : Finset (Fin r)) (j : Fin r)
    (hj : j ∈ U) (hmax : ∀ i ∈ U, i ≤ j) :
    pr (fun a : Fin r → K => U ⊆ forced Y a) ≤
      pr (fun a : Fin r → K => U.erase j ⊆ forced Y a) *
        ((Y.card : ℝ)^2 * (2^r)^2 / Fintype.card K) := by
  rw [pr_redraw j]
  unfold pr
  rw [← avg_mul']
  apply avg_le
  intro a
  have sub (x : K) (h : U ⊆ forced Y (Function.update a j x)) :
      U.erase j ⊆ forced Y a ∧ x ∈ choices Y a j := by
    constructor
    · intro i hi
      obtain ⟨hne,hi'⟩ := mem_erase.mp hi
      have hh := (mem_filter.mp (h hi')).2
      rw [Function.update_of_ne hne, choices_update Y a (hmax i hi')] at hh
      exact mem_filter.mpr ⟨mem_univ _,hh⟩
    · have hh := (mem_filter.mp (h hj)).2
      rwa [Function.update_self, choices_update Y a le_rfl] at hh
  refine (pr_le sub).trans ?_
  by_cases h : U.erase j ⊆ forced Y a
  · simp only [h, true_and, if_true, one_mul]
    rw [pr_card]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simp only [filter_mem_eq_inter, univ_inter]
    exact_mod_cast choices_card Y a j
  · simp [h, pr, avg]

lemma pr_forced_set (Y : Finset K) (U : Finset (Fin r)) :
    pr (fun a : Fin r → K => U ⊆ forced Y a) ≤
      ((Y.card : ℝ)^2 * (2^r)^2 / Fintype.card K)^U.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with h|h
    · rw [h,card_empty,pow_zero]
      exact pr_le_one _
    let j := U.max' h
    have hj : j ∈ U := U.max'_mem h
    refine (pr_forced_step Y U j hj fun i hi => U.le_max' i hi).trans ?_
    rw [← card_erase_add_one hj, pow_succ]
    exact mul_le_mul_of_nonneg_right (ih _ (erase_ssubset hj)) (by positivity)

lemma pr_contains (Y : Finset K) (r : ℕ) (hb : 2^b ≤ Y.card) :
    pr (fun a : Cube K r => ∀ y ∈ Y, y ∈ cube a) ≤
      2^r * ((Y.card : ℝ)^2 * (2^r)^2 / Fintype.card K)^b := by
  let D := powersetCard b (univ : Finset (Fin r))
  have sub : ∀ a : Cube K r, (∀ y ∈ Y, y ∈ cube a) →
      ∃ U ∈ D, U ⊆ forced Y a.2 := by
    intro a ha
    have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (hb.trans (forced_many (fun _ hy => ha _ hy)))
    obtain ⟨U,hu,hc⟩ := exists_subset_card_eq h
    exact ⟨U,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,hu⟩
  refine (pr_le sub).trans ?_
  rw [pr_snd (X := K) (P := fun a => ∃ U ∈ D, U ⊆ forced Y a)]
  have he (U) (hu : U ∈ D) := (mem_powersetCard.mp hu).2 ▸ pr_forced_set Y U
  refine (pr_exists_le D (fun U a => U ⊆ forced Y a) he).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hc : D.card ≤ 2^r := by simpa using card_le_univ D
  exact_mod_cast hc

end ShortRecords.Table
