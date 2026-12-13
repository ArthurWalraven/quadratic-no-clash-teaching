import ShortRecords.Table.Trials

/-!
# Simultaneously meeting all list, density and trace requirements
-/

open Finset Real
open scoped Classical

noncomputable section

namespace ShortRecords.Table

variable {K : Type} [Field K] {q m R r C u b : ℕ}

structure Errors (q m R r n u b : ℕ) : Prop where
  large : 4 < q
  rateBound : rate q 0 ≤ 1
  logBound : 16 ≤ log q
  miss : ((R : ℝ) * ((q+1) * n) + 1)^q * exp (-(m * (1 / (q : ℝ)^5))) ≤ 1 / (q : ℝ)
  thin : ((m : ℝ) * q) * exp (-(R / (q : ℝ))) ≤ 1 / (q : ℝ)
  colors : ((R : ℝ) * m * rate q 0 ^ u)^u ≤ 1 / (q : ℝ)
  values : ((n : ℝ) * m * (2^r * ((2^b : ℝ)^2 * (2^r)^2 / n)^b))^(2^b) ≤ 1 / (q : ℝ)

def Realization (q m R r C : ℕ) (K : Type) [Field K] : Prop :=
  ∃ (d : Fin m → Fin R → Fin q) (F : Fin m → Cube K r),
    GoodTables q (levels q) m R r C K (fun c g s => vote s (d g c)) F ∧
    ∀ g s, 0 < s → s ≤ q → Dense q s (d g)

variable [Fintype K] [NeZero q]

lemma jointly (hw : WideAvoid q r K) (he : Errors q m R r (Fintype.card K) u b) :
    ∃ w : Fin m → Trial q R r K, ¬Miss w ∧ ¬Thin w ∧ ¬BadColors u w ∧ ¬BadValues (2^b) w := by
  let W := Fin m → Trial q R r K
  let P (w : W) := Miss w ∨ Thin w ∨ BadColors u w ∨ BadValues (2^b) w
  have hm := (miss_pr m R hw).trans he.miss
  have ht := (thin_pr m R r K he.rateBound he.logBound).trans he.thin
  have hc := (colors_pr (q := q) m R r u K).trans he.colors
  have hv := (values_pr (q := q) m R r b K).trans he.values
  have hh : pr P ≤ 1 / (q : ℝ) + (1 / q + (1 / q + 1 / q)) := by
    exact (pr_or _ _).trans (add_le_add hm
      ((pr_or _ _).trans (add_le_add ht ((pr_or _ _).trans (add_le_add hc hv)))))
  have hq : (4 : ℝ) < q := by exact_mod_cast he.large
  have hlt : 1 / (q : ℝ) + (1 / q + (1 / q + 1 / q)) < 1 := by
    rw [← add_div, ← add_div, ← add_div, div_lt_one (by linarith)]
    linarith
  obtain ⟨w,hn⟩ := pr_good (hh.trans_lt hlt)
  exact ⟨w,by simpa only [P,not_or] using hn⟩

/-- Only valid trials can serve as witnesses. Replace every invalid cube by
the one witnessing the empty list, leaving all ordinary tests unchanged. -/
lemma realize (hw : WideAvoid q r K) (he : Errors q m R r (Fintype.card K) u b)
    (hC : 4 ≤ C) (hCu : 2 * u ≤ C) (hCb : 2 * 2^b ≤ C) :
    Realization q m R r C K := by
  obtain ⟨w,hmiss,hthin,hcolor,hvalue⟩ := jointly hw he
  have hits (S : Finset (Item R K)) (h : Fit q S) : ∃ g, Hit S (w g) := by
    by_contra! h'
    exact hmiss ⟨S, lists_iff.mpr h,h'⟩
  have hd (g : Fin m) (s : ℕ) (hs : 0 < s) (hsq : s ≤ q) : Dense q s (w g).1 :=
    by_contra fun hn => hthin ⟨(g,s),mem_product.mpr ⟨mem_univ _,mem_Icc.mpr
      ⟨hs,hsq⟩⟩,hn⟩
  obtain ⟨g₀,h₀⟩ := hits ∅ (by simp [Fit,Quota])
  let pick (g : Fin m) := if #(cube (w g).2) = 2^r then g else g₀
  refine ⟨fun g => (w g).1,fun g => (w (pick g)).2,?_,hd⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro g
    unfold pick
    split
    · assumption
    exact h₀.2.1
  · intro S hsq hq
    obtain ⟨g,hg⟩ := hits S ⟨hsq,hq⟩
    refine ⟨g,fun x hx => ⟨hg.1 x hx,?_⟩⟩
    rw [show pick g = g from if_pos hg.2.1]
    exact hg.2.2 x.2.2 (mem_image_of_mem _ hx)
  · intro g s hs hsq
    exact dense_bound (hd g s hs hsq) hC hs hsq ((rate_le (Nat.zero_le _)).trans he.rateBound)
  · intro J _ c t
    exact pass_count hCu (fun c g s => vote s ((w g).1 c))
      (fun _ _ _ _ h => vote_mono _ h) hcolor c t
  · intro J _ y
    exact cube_count hCb (fun g => (w g).2) hvalue pick y

end ShortRecords.Table
