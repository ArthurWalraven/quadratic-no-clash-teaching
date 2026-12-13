import ShortRecords.Band

open Finset NQT
open scoped Classical

noncomputable section

namespace ShortRecords

open Real

variable {q k m R r C M : ℕ} {K : Type} [Field K]
  {pass : Test R m} {F : Fin m → Cube K r}

def solutions (pass : Test R m) (U : Finset (Demand q m)) :
    Finset (Key q m → Fin R) := univ.filter fun χ => Checks pass χ U

theorem solutions_le {U : Finset (Demand q m)} {z : ℝ}
    (hi : Set.InjOn Prod.fst (↑U : Set (Demand q m)))
    (hs : ∀ x ∈ U, (↑(#(univ.filter fun c => pass c x.2.1 x.2.2)) : ℝ) ≤ R * exp z) :
    (#(solutions pass U) : ℝ) ≤
      (Fintype.card (Key q m → Fin R) : ℝ) * exp (#U*z) := by
  let V := U.image Prod.fst
  let G := fun a : Key q m => (univ : Finset (Fin R)).filter fun c =>
    ∀ x ∈ U, x.1 = a → pass c x.2.1 x.2.2
  have sub : solutions pass U ⊆ Fintype.piFinset G := by
    intro χ hχ
    apply Fintype.mem_piFinset.mpr
    intro a
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro x hx rfl
    exact (mem_filter.mp hχ).2 _ hx
  have hG (a : Key q m) : (#(G a) : ℝ) ≤ R * exp (if a ∈ V then z else 0) := by
    split_ifs with ha
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      refine le_trans (b := (↑(#(univ.filter fun c => pass c x.2.1 x.2.2)) : ℝ)) ?_ (hs x hx)
      exact Nat.cast_le.mpr (card_le_card fun c hc =>
        mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2 x hx rfl⟩)
    · rw [exp_zero,mul_one]
      exact Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin _))
  have hV : #V = #U := card_image_of_injOn hi
  calc
    _ ≤ (#(Fintype.piFinset G) : ℝ) := Nat.cast_le.mpr (card_le_card sub)
    _ = ∏ a, (#(G a) : ℝ) := by rw [Fintype.card_piFinset,Nat.cast_prod]
    _ ≤ ∏ a, R * exp (if a ∈ V then z else 0) :=
      prod_le_prod (fun _ _ => by positivity) (fun a _ => hG a)
    _ = _ := by
      rw [prod_mul_distrib,← exp_sum,prod_const,card_univ,sum_ite_mem,univ_inter,
        sum_const,nsmul_eq_mul,hV,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

theorem density_short (ht : GoodTables q k m R r C K pass F)
    (hq : 0 < q) (hc : 0 < C) {s t : ℕ} (g : Fin m) (h₁ : 0 < s) (h₂ : s ≤ q)
    (h₃ : s*t^2 ≤ 2*q) :
    (↑(#(univ.filter fun c => pass c g s)) : ℝ) ≤
      R * exp (-(log k * t / (2*C*q))) := by
  have hsq : (t : ℝ) * √(q * (s : ℝ)) ≤ 2*q := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    calc
      _ = q * ((s : ℝ)*t^2) := by ring
      _ ≤ q * (2*(q : ℝ)) := mul_le_mul_of_nonneg_left (by exact_mod_cast h₃) (by positivity)
      _ ≤ _ := by nlinarith
  refine (ht.density g s h₁ h₂).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg ?_)) (by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul_of_nonneg_left hsq (mul_nonneg (log_natCast_nonneg k) (Nat.cast_nonneg C))
  linarith

theorem solutions_bound (ht : GoodTables q k m R r C K pass F)
    (hk : 0 < k) (hq : 0 < q) (hc : 0 < C) {U : Finset (Demand q m)}
    (h : Costly C M U) :
    #(solutions pass U) * k^(200*M) ≤ Fintype.card (Key q m → Fin R) := by
  obtain ⟨hi,t,_,hh,hs⟩ := h
  have hl := solutions_le hi (pass := pass)
    (z := -(log k * t / (2*C*q))) (fun x hx =>
      density_short ht hq hc x.2.1 (hs _ hx).1 (hs _ hx).2.1 (hs _ hx).2.2)
  have he : (#U : ℝ) * -(log k * t / (2*C*q)) ≤ -((200*M : ℕ) * log k) := by
    rw [mul_neg,neg_le_neg_iff,← mul_div_assoc,le_div_iff₀ (by positivity)]
    push_cast
    have hh' : 400 * (C : ℝ) * M * q ≤ #U * (t : ℝ) := by exact_mod_cast hh
    linarith [mul_le_mul_of_nonneg_right hh' (log_natCast_nonneg k)]
  have h' := (hl.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity)))
  rw [exp_neg,exp_nat_mul,exp_log (by exact_mod_cast hk : (0 : ℝ) < k),← div_eq_mul_inv,
    le_div_iff₀ (by positivity)] at h'
  exact_mod_cast h'

end ShortRecords
