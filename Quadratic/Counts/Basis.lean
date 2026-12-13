import Quadratic.Counts.Size

open Finset Filter NQT Module
open scoped Classical

noncomputable section

namespace Quadratic.Counts

open ShortRecords.Polynomial

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {q k m N L u : ℕ}

theorem interpolate {v : Fin N → V} (h : LinearIndependent K v) (b : Fin N → K) :
    ∃ f : Dual K V, ∀ i, f (v i) = b i := by
  obtain ⟨f,hf⟩ := LinearMap.exists_extend ((Finsupp.linearCombination K b).comp h.repr)
  refine ⟨f,fun i => ?_⟩
  let x : Submodule.span K (Set.range v) := ⟨v i,Submodule.subset_span ⟨i,rfl⟩⟩
  have he := LinearMap.congr_fun hf x
  rwa [LinearMap.comp_apply,LinearMap.comp_apply,h.repr_eq_single i x rfl,
    Finsupp.linearCombination_single,one_smul] at he

def values (K : Type) : Encode K K :=
  ⟨fun x _ => x,fun _ _ h => congrFun h 0⟩

def tensor (z : Fin L → K) := phi (values K) univ z

theorem interpolate_coord (z w : Fin L → K) (i : Fin L)
    (h : ∀ j, j ≠ i → z j = w j) :
    tensor w = w i • tensor (Function.update z i 1) +
      (1-w i) • tensor (Function.update z i 0) := by
  funext t
  simp only [tensor,phi,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have he (x : K) :
      ∏ j ∈ univ.erase i, factor (values K) (Function.update z i x j) (t j) =
      ∏ j ∈ univ.erase i, factor (values K) (w j) (t j) := by
    refine prod_congr rfl fun j hj => ?_
    have hj := (mem_erase.mp hj).1
    rw [Function.update_of_ne hj,h j hj]
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ
    (fun j => factor (values K) (Function.update z i 1 j) (t j)) (mem_univ i),
    ← mul_prod_erase univ (fun j => factor (values K) (Function.update z i 0 j) (t j))
      (mem_univ i),he,he,Function.update_self,Function.update_self]
  have val (x : K) (j : Fin 13) : values K x j = x := rfl
  cases t i with
  | none => simp only [factor]; ring
  | some a => simp only [factor,val]; ring

theorem affine_eval (f : Dual K (Features K L)) (z : Fin L → K) (i : Fin L) :
    ∃ a : K × K, ∀ w, (∀ j, j ≠ i → z j = w j) → f (tensor w) = affine a (w i) := by
  let g (x : K) := f (tensor (Function.update z i x))
  refine ⟨(g 1 - g 0,g 0),fun w hw => ?_⟩
  rw [interpolate_coord z w i hw,map_add,map_smul,map_smul]
  simp only [affine,g,smul_eq_mul]
  ring

variable [Fintype K]

theorem low (s : Size q k m N L u) (hK : Fintype.card K ≤ k^61) (A : Finset (Fin L → K))
    (W : Submodule K (Features K L)) (hw : ∀ z ∈ A, tensor z ∈ W) (hd : finrank K W ≤ N) :
    #A ≤ 2^(400*L) := by
  have hn : N ≤ 2^(6*u) := by
    rw [s.budget,mul_comm 6 u,pow_mul]
    exact Nat.pow_le_pow_left s.bits _
  have hinj : Function.Injective (plot (univ : Finset (Fin L)) (B := K)) := by
    intro x y he
    funext j
    have hh := (mem_plot (z := x)).mpr (show j ∈ univ ∧ x j = x j from ⟨mem_univ _,rfl⟩)
    rw [he] at hh
    exact (mem_plot.mp hh).2.symm
  have hb : L * Fintype.card K + 1 ≤ k^63 := by
    refine (Nat.add_le_add_right (Nat.mul_le_mul s.small hK) 1).trans ?_
    rw [show k*k^61 = k^62 by ring]
    exact s.succ_pow _
  rw [← card_image_of_injective A hinj]
  refine (plot_card (values K) A hw (hd.trans hn)).trans ?_
  refine (Nat.pow_le_pow_left (hb.trans (Nat.pow_le_pow_left s.bits _)) _).trans ?_
  rw [←pow_mul,←pow_mul,s.group]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith [sq_nonneg u]

theorem extract (s : Size q k m N L u) (hK : Fintype.card K ≤ k^61)
    (A : Finset (Fin L → K)) (ha : 2^(400*L) < #A) :
    ∃ z : Fin N → Fin L → K, (∀ i, z i ∈ A) ∧ LinearIndependent K (fun i => tensor (z i)) := by
  let T := Set.range fun z : A => tensor z.val
  obtain ⟨B,hB,he,hi⟩ := exists_linearIndependent K T
  have hh : N ≤ Fintype.card ↥B := by
    by_contra! h
    apply ha.not_ge
    apply low s hK A (Submodule.span K B)
    · intro z hz
      rw [he]
      exact Submodule.subset_span ⟨⟨z,hz⟩,rfl⟩
    have hr : Set.range (Subtype.val : ↥B → Features K L) = B := by ext; simp
    rw [← finrank_span_eq_card hi,hr] at h
    exact h.le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin N) ≤ Fintype.card ↥B by simpa using hh)
  choose x hx using fun i => hB (e i).property
  refine ⟨fun i => (x i).val,fun i => (x i).property,?_⟩
  have heq : (fun i => tensor (x i).val) = Subtype.val ∘ e := funext hx
  rw [heq]
  exact hi.comp _ e.injective

end Quadratic.Counts

end
