import ShortRecords.Polynomial.Features
import ShortRecords.Polynomial.ZeroPatterns

noncomputable section

open Finset
open scoped Classical

namespace ShortRecords.Polynomial

open MvPolynomial

variable {Γ K : Type} [Field K] [Fintype K] {k m L r u : ℕ}

abbrev Coins (Γ K : Type) (L : ℕ) := Γ × Fin L → Terms K L → K

def oracle (e : Encode (Slot k m) K) (c : Coins Γ K L) : Oracle Γ K k m L :=
  fun γ j z => ∑ t, c (γ,j) t * phi e (Iio j) z t

theorem oracle_past (e : Encode (Slot k m) K) (c : Coins Γ K L)
    (γ : Γ) (j : Fin L) (z z' : History k m L) (h : ∀ b < j, z b = z' b) :
    oracle e c γ j z = oracle e c γ j z' := by
  apply sum_congr rfl
  intro t _
  congr 1
  exact prod_congr rfl (fun b hb => by rw [h b (mem_Iio.mp hb)])

abbrev Vars (L r : ℕ) := Fin L × (Fin 13 ⊕ Option (Fin r))

def point (e : Encode (Slot k m) K) (F : Fin m → Cube K r)
    (zg : History k m L × (Fin L → Fin m)) : Vars L r → K
  | (b,.inl i) => e (zg.1 b) i
  | (b,.inr none) => (F (zg.2 b)).1
  | (b,.inr (some i)) => (F (zg.2 b)).2 i

def linearFactor (r : ℕ) (e : Encode (Slot k m) K) (source : Fin L → Option (Slot k m))
    (j : Fin L) : Factor K → MvPolynomial (Vars L r) K
  | none => 1
  | some (i,a) => (match source j with
      | none => X (j,.inl i)
      | some z => C (e z i)) - C a

def response (r : ℕ) (e : Encode (Slot k m) K) (c : Coins Γ K L)
    (γ : Γ) (source : Fin L → Option (Slot k m)) (j : Fin L) : MvPolynomial (Vars L r) K :=
  ∑ t, C (c (γ,j) t) * ∏ b ∈ Iio j, linearFactor r e source b (t b)

def vertex (K : Type) [Field K] (j : Fin L) (T : Finset (Fin r)) : MvPolynomial (Vars L r) K :=
  X (j,.inr none) + ∑ i ∈ T, X (j,.inr (some i))

def query (r : ℕ) (e : Encode (Slot k m) K) (c : Coins Γ K L)
    (γ : Γ) (M : Finset (Fin L)) (source : Fin L → Option (Slot k m)) :
    MvPolynomial (Vars L r) K :=
  ∏ j ∈ M, ∏ T : Finset (Fin r), (response r e c γ source j - vertex K j T)

variable (e : Encode (Slot k m) K) (c : Coins Γ K L) (F : Fin m → Cube K r)
    (γ : Γ) (M : Finset (Fin L)) (source : Fin L → Option (Slot k m))
    (zg : History k m L × (Fin L → Fin m))

omit [Fintype K] in
theorem factor_eval (b : Fin L) (t : Factor K) :
    aeval (point e F zg) (linearFactor r e source b t) =
      factor e ((source b).getD (zg.1 b)) t := by
  cases t with
  | none => simp [linearFactor,factor]
  | some t => cases h : source b <;> simp [linearFactor,h,factor,point]

theorem response_eval (j : Fin L) :
    aeval (point e F zg) (response r e c γ source j) =
      oracle e c γ j (fun b => (source b).getD (zg.1 b)) := by
  simp only [response,map_sum,map_mul,map_prod,aeval_C,factor_eval,oracle,phi]
  rfl

omit [Fintype K] in
theorem vertex_eval (j : Fin L) (T : Finset (Fin r)) :
    aeval (point e F zg) (vertex K j T) =
      (F (zg.2 j)).1 + ∑ i ∈ T, (F (zg.2 j)).2 i := by
  simp [vertex,point]

theorem query_eval :
    eligible F (oracle e c) γ M source zg ↔
      aeval (point e F zg) (query r e c γ M source) ≠ 0 := by
  simp only [eligible, query, map_prod, prod_ne_zero_iff, mem_univ, forall_const,
    map_sub, response_eval, vertex_eval, sub_ne_zero, cube, mem_image, true_and, not_exists]
  exact forall_congr' fun j => forall_congr' fun _ => forall_congr' fun _ => ne_comm

omit [Fintype K] in
theorem factor_degree (b : Fin L) (t : Factor K) :
    (linearFactor r e source b t).totalDegree ≤ 1 := by
  cases t with
  | none => simp [linearFactor]
  | some t => cases h : source b <;> simp only [linearFactor,h] <;>
      exact (totalDegree_sub_C_le _ _).trans (by simp)

theorem response_degree (j : Fin L) : (response r e c γ source j).totalDegree ≤ L := by
  apply totalDegree_finsetSum_le
  intro t _
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  refine (prod_degree (s := Iio j) (fun i _ => factor_degree e source i (t i))).trans ?_
  simp

omit [Fintype K] in
theorem vertex_degree (K : Type) [Field K] (j : Fin L) (T : Finset (Fin r)) :
    (vertex K j T).totalDegree ≤ 1 :=
  (totalDegree_add ..).trans (max_le (by simp) (totalDegree_finsetSum_le (by simp)))

theorem query_degree (hL : L = u^2) (hr : 2^r ≤ (u+1)^2) :
    (query r e c γ M source).totalDegree ≤ (u+1)^6 := by
  have h (j : Fin L) (T : Finset (Fin r)) :
      (response r e c γ source j - vertex K j T).totalDegree ≤ L+1 :=
    (totalDegree_sub ..).trans (max_le ((response_degree e c γ source j).trans (by omega))
      ((vertex_degree K j T).trans (by omega)))
  have ht (j : Fin L) :
      (∏ T : Finset (Fin r), (response r e c γ source j - vertex K j T)).totalDegree ≤
        2^r * (L+1) := by
    simpa using prod_degree (s := univ) (fun T _ => h j T)
  have hm : #M ≤ L := by simpa using card_le_univ M
  refine (prod_degree (s := M) (fun j _ => ht j)).trans ?_
  calc #M * (2^r * (L+1)) ≤ (u+1)^2 * ((u+1)^2 * (u+1)^2) := by
         have h : L + 1 ≤ (u+1)^2 := by rw [hL]; nlinarith [Nat.zero_le u]
         exact Nat.mul_le_mul (hm.trans ((Nat.le_succ L).trans h)) (Nat.mul_le_mul hr h)
    _ = _ := by ring

theorem count (hL : L = u^2) (hr : 2^r ≤ (u+1)^2)
    (J : Type) [Fintype J] (γ : J → Γ) (M : J → Finset (Fin L))
    (source : J → Fin L → Option (Slot k m)) :
    #(univ.image fun zg : History k m L × (Fin L → Fin m) =>
      fun i : J => decide (eligible F (oracle e c) (γ i) (M i) (source i) zg)) ≤
        (1 + Fintype.card J * (u+1)^6)^(16*L*(r+1)) := by
  have hv : Fintype.card (Vars L r) ≤ 16*L*(r+1) := by
    simp [Vars]
    nlinarith
  refine (pattern_count _ (point e F) (fun i => query r e c (γ i) (M i) (source i))
    ((u+1)^6) (fun i => query_degree e c (γ i) (M i) (source i) hL hr) ?_).trans
    (Nat.pow_le_pow_right (by omega) hv)
  intro zg i
  rw [decide_eq_true_eq]
  exact query_eval e c F _ _ _ zg

end ShortRecords.Polynomial

end
