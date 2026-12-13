import ShortRecords.Table.Uniform

/-!
# Sampling all parameters of an affine cube
-/

open Finset
open scoped Classical

noncomputable section

namespace ShortRecords.Table

variable {K : Type} [Field K] {r : ℕ}

def Inside (P : K → Prop) (a : Cube K r) : Prop :=
  ∀ T : Finset (Fin r), P (a.1 + ∑ i ∈ T, a.2 i)

/-- The two parallel halves have independent uniform origins for fixed tail directions. -/
def halves (K : Type) [Field K] (r : ℕ) :
    ((Fin r → K) × K × K) ≃ Cube K (r + 1) where
  toFun p := (p.2.1, Fin.cons (p.2.2 - p.2.1) p.1)
  invFun a := (Fin.tail a.2, a.1, a.2 0 + a.1)
  left_inv p := by simp
  right_inv a := by simp

lemma combine_halves (P : K → Prop) (a : Fin r → K) (x z : K)
    (hx : Inside P (x,a)) (hz : Inside P (z,a)) :
    Inside P (halves K r (a,x,z)) := by
  intro T
  let U := univ.filter fun i : Fin r => i.succ ∈ T
  have he : (∑ i ∈ T, Fin.cons (z - x) a i) =
      (if 0 ∈ T then z - x else 0) + ∑ i ∈ U, a i := by
    rw [← Fintype.sum_ite_mem T, Fin.sum_univ_succ]
    simp [U, sum_filter]
  change P (x + ∑ i ∈ T, Fin.cons (z - x) a i)
  rw [he, ← add_assoc]
  split
  · rw [add_sub_cancel]
    exact hz U
  · rw [add_zero]
    exact hx U

lemma wide_of_inj {a : Cube K r}
    (h : Function.Injective fun U : Finset (Fin r) => ∑ i ∈ U, a.2 i) :
    #(cube a) = 2^r := by
  unfold cube
  rw [card_image_of_injective]
  · simp
  exact fun _ _ he => h (add_left_cancel he)

lemma outside_of_inside {Y : Finset K} {a : Cube K r} (h : Inside (· ∉ Y) a) :
    ∀ y ∈ Y, y ∉ cube a := by
  intro y hy hc
  obtain ⟨T,_,rfl⟩ := mem_image.mp hc
  exact h T hy

variable [Fintype K]

lemma pr_inside (P : K → Prop) (r : ℕ) :
    pr P ^ (2^r) ≤ pr (fun a : Cube K r => Inside P a) := by
  induction r with
  | zero =>
    simp only [pow_zero, pow_one]
    rw [← pr_fst (Y := Fin 0 → K) P]
    refine pr_le fun a ha T => ?_
    have he : T = ∅ := by ext i; exact Fin.elim0 i
    simpa [he] using ha
  | succ r ih =>
    let f (a : Fin r → K) := pr (fun x : K => Inside P (x,a))
    have ih' : pr P ^ (2^r) ≤ avg f := by
      rw [pr_pair] at ih
      unfold pr at ih
      rw [avg_comm] at ih
      exact ih
    rw [pow_succ 2, pow_mul]
    refine (pow_le_pow_left₀ (pow_nonneg (pr_nonneg _) _) ih' 2).trans
      ((sq_avg_le f).trans ?_)
    rw [← pr_equiv (halves K r), pr_pair]
    apply avg_le
    intro a
    unfold f
    rw [sq, ← pr_and]
    exact pr_le fun x hx => combine_halves P a x.1 x.2 hx.1 hx.2

omit [Fintype K] in
lemma sum_update_outside {j : Fin r} {U : Finset (Fin r)} (hj : j ∉ U)
    (a : Fin r → K) (x : K) :
    (∑ i ∈ U, Function.update a j x i) = ∑ i ∈ U, a i :=
  sum_congr rfl fun i hi => Function.update_of_ne (by rintro rfl; exact hj hi) _ _

lemma collision_le {U V : Finset (Fin r)} (h : ¬U ⊆ V) :
    pr (fun a : Fin r → K => (∑ i ∈ U, a i) = ∑ i ∈ V, a i) ≤
      1 / (Fintype.card K : ℝ) := by
  obtain ⟨j,hj,hj'⟩ := not_subset.mp h
  rw [pr_redraw j, ← avg_const (X := Fin r → K) (1 / (Fintype.card K : ℝ))]
  apply avg_le
  intro a
  rw [pr_card]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have he (x : K) : (∑ i ∈ U, Function.update a j x i) =
      x + ∑ i ∈ U.erase j, a i := by
    rw [← add_sum_erase U _ hj, Function.update_self, sum_update_outside (notMem_erase _ _)]
  rw [Nat.cast_le_one]
  refine card_le_one.mpr ?_
  intro x hx z hz
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hz).2
  rw [he, sum_update_outside hj'] at h₁ h₂
  exact add_right_cancel (h₁.trans h₂.symm)

lemma pr_narrow (K : Type) [Field K] [Fintype K] (r : ℕ) :
    pr (fun a : Cube K r => #(cube a) ≠ 2^r) ≤
      (2^r : ℝ)^2 / Fintype.card K := by
  let D := univ.filter fun w : Finset (Fin r) × Finset (Fin r) => ¬w.1 ⊆ w.2
  let P (w : Finset (Fin r) × Finset (Fin r)) (a : Fin r → K) :=
    (∑ i ∈ w.1, a i) = ∑ i ∈ w.2, a i
  have sub : ∀ a : Cube K r, #(cube a) ≠ 2^r → ∃ w ∈ D, P w a.2 := by
    intro a h
    obtain ⟨U,V,he,hne⟩ := Function.not_injective_iff.mp (mt wide_of_inj h)
    by_cases h₁ : U ⊆ V
    · exact ⟨(V,U), mem_filter.mpr ⟨mem_univ _, fun h' => hne (Subset.antisymm h₁ h')⟩, he.symm⟩
    exact ⟨(U,V),mem_filter.mpr ⟨mem_univ _,h₁⟩,he⟩
  refine (pr_le sub).trans ?_
  rw [pr_snd (X := K) (P := fun a => ∃ w ∈ D, P w a)]
  refine (pr_exists_le D P (fun w hw => collision_le (K := K) (mem_filter.mp hw).2)).trans ?_
  rw [mul_one_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hd : D.card ≤ (2^r)^2 := by
    simpa [sq] using card_filter_le univ (fun w : Finset (Fin r) × Finset (Fin r) =>
      ¬w.1 ⊆ w.2)
  exact_mod_cast hd

lemma pr_wide_avoid (Y : Finset K) (r : ℕ) :
    (1 - (Y.card : ℝ) / Fintype.card K) ^ (2^r) - (2^r : ℝ)^2 / Fintype.card K ≤
      pr (fun a : Cube K r => #(cube a) = 2^r ∧ ∀ y ∈ Y, y ∉ cube a) := by
  have hc : pr (fun x : K => x ∈ Y) = (Y.card : ℝ) / Fintype.card K := by
    rw [pr_card]
    simp
  rw [← hc, ← pr_not, sub_le_iff_le_add]
  refine (pr_inside (· ∉ Y) r).trans ?_
  refine le_trans ?_ ((pr_or _ _).trans (add_le_add le_rfl (pr_narrow K r)))
  apply pr_le
  intro a ha
  exact or_iff_not_imp_right.mpr fun hn => ⟨not_not.mp hn, outside_of_inside ha⟩

end ShortRecords.Table
