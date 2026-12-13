import ShortRecords.Polynomial.Triangular

noncomputable section

open Finset
open scoped Classical

namespace ShortRecords.Polynomial

open Module MvPolynomial

variable {K A X J : Type} [Field K]

theorem prod_degree {p : J → MvPolynomial X K} {s : Finset J} {d : ℕ}
    (h : ∀ i ∈ s, (p i).totalDegree ≤ d) :
    (∏ i ∈ s, p i).totalDegree ≤ #s * d := by
  refine (totalDegree_finsetProd s p).trans ((sum_le_sum h).trans ?_)
  simp

theorem degree_rank (K X : Type) [Field K] [Fintype X] (n : ℕ) :
    finrank K (restrictDegree X K n) ≤ (n + 1)^Fintype.card X := by
  let S : Set (X →₀ ℕ) := {e | ∀ i, e i ≤ n}
  let toBox (e : S) (i : X) : Fin (n+1) := ⟨e.val i, Nat.lt_succ_of_le (e.property i)⟩
  have he : Function.Injective toBox := by
    intro e e' h
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  let _ : Fintype S := Fintype.ofInjective toBox he
  change finrank K (restrictSupport K S) ≤ _
  rw [finrank_eq_card_basis (basisRestrictSupport K S)]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective toBox he

/-- Only per-coordinate degree is used in the dimension bound. For a window
of polylogarithmic length this incurs no extra asymptotic factor. -/
theorem pattern_count [Fintype A] [Fintype J] [Fintype X]
    (run : A → J → Bool) (a : A → X → K) (p : J → MvPolynomial X K) (d : ℕ)
    (hd : ∀ i, (p i).totalDegree ≤ d)
    (he : ∀ z i, run z i = true ↔ aeval (a z) (p i) ≠ 0) :
    #(univ.image run) ≤ (1 + Fintype.card J * d)^Fintype.card X := by
  let pat (z : A) := univ.filter fun i => run z i = true
  let B := univ.image pat
  have heq : univ.image run = B.image (fun s i => decide (i ∈ s)) := by
    dsimp [B]
    rw [image_image]
    congr 1
    funext z i
    simp [pat]
  rw [heq]
  refine card_image_le.trans ?_
  have hrep (t : B) : ∃ z, pat z = t.val := by
    obtain ⟨z,_,he⟩ := mem_image.mp t.property
    exact ⟨z,he⟩
  choose x hx using hrep
  have hm (t : B) (i : J) : i ∈ t.val ↔ aeval (a (x t)) (p i) ≠ 0 := by
    rw [← he, ← hx]
    simp [pat]
  let v (t : B) := ∏ i ∈ t.val, p i
  let l (t : B) : MvPolynomial X K →ₗ[K] K := (aeval (a (x t))).toLinearMap
  have hi : LinearIndependent K v := by
    apply triangular B v l
    · intro t
      change aeval (a (x t)) (∏ i ∈ t.val, p i) ≠ 0
      rw [map_prod]
      exact prod_ne_zero_iff.mpr (fun i ih => (hm t i).mp ih)
    intro t s hn
    obtain ⟨i,hs,ht⟩ := not_subset.mp hn
    change aeval (a (x t)) (∏ i ∈ s.val, p i) = 0
    rw [map_prod]
    exact prod_eq_zero hs (by_contra fun h => ht ((hm t i).mpr h))
  have hv (t : B) : v t ∈ restrictDegree X K (Fintype.card J * d) := by
    apply restrictTotalDegree_le_restrictDegree
    rw [mem_restrictTotalDegree]
    exact (prod_degree (s := t.val) (fun i _ => hd i)).trans
      (Nat.mul_le_mul_right d (card_le_univ t.val))
  rw [Nat.add_comm 1]
  simpa using (rank_lower hi hv).trans (degree_rank K X (Fintype.card J * d))

end ShortRecords.Polynomial

end
