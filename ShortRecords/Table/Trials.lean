import ShortRecords.Table.Quota
import ShortRecords.Table.Rectangle
import ShortRecords.Table.CubeSparse

/-!
# Independent trials with a common version for both tests
-/

open Finset Real
open scoped Classical

noncomputable section

namespace ShortRecords.Table

variable {X Y K : Type} {q m R r b : ℕ}

lemma small_sets (E : Finset X) (q : ℕ) :
    #(E.powerset.filter fun S => S.card ≤ q) ≤ (E.card + 1)^q := by
  let F := univ.filter fun A : Finset E => A.card ≤ q
  have hc : F.card ≤ (E.card + 1)^q := by
    simpa only [Fintype.card_coe] using NQT.card_filter_card_le (α := E) q
  let f (A : Finset E) := A.map (Function.Embedding.subtype (· ∈ E))
  refine (card_le_card (t := F.image f) ?_).trans (card_image_le.trans hc)
  intro S hs
  obtain ⟨h,hc'⟩ := mem_filter.mp hs
  have he := filter_true_of_mem (p := (· ∈ E)) (mem_powerset.mp h)
  refine mem_image.mpr ⟨S.subtype (· ∈ E), mem_filter.mpr ⟨mem_univ _,?_⟩, ?_⟩
  · rwa [card_subtype,he]
  · exact (subtype_map _).trans he

lemma rectangle_pr [Fintype X] [Nonempty X] [Fintype Y]
    (m : ℕ) (P : X → Y → Prop) (b : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ U : Finset Y, U.card = b → pr (fun x => ∀ y ∈ U, P x y) ≤ p) :
    pr (fun w : Fin m → X => Rectangle b (fun g y => P (w g) y)) ≤
      ((Fintype.card Y : ℝ) * m * p)^b := by
  let D := powersetCard b (univ : Finset Y) ×ˢ powersetCard b (univ : Finset (Fin m))
  let A (u : Finset Y × Finset (Fin m)) (w : Fin m → X) := ∀ g ∈ u.2, ∀ y ∈ u.1, P (w g) y
  have sub : ∀ w : Fin m → X, Rectangle b (fun g y => P (w g) y) → ∃ u ∈ D, A u w := by
    rintro w ⟨U,G,hu,hg,hw⟩
    exact ⟨(U,G), mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hu⟩,
      mem_powersetCard.mpr ⟨subset_univ _,hg⟩⟩, hw⟩
  have ha (u) (hu : u ∈ D) : pr (A u) ≤ p^b := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hu
    have hc := (mem_powersetCard.mp h₂).2
    rw [show A u = (fun w => ∀ g ∈ u.2, ∀ y ∈ u.1, P (w g) y) from rfl,
      pr_all u.2 (fun _ x => ∀ y ∈ u.1, P x y), prod_const, hc]
    exact pow_le_pow_left₀ (pr_nonneg _) (h _ (mem_powersetCard.mp h₁).2) _
  refine (pr_le sub).trans ((pr_exists_le D A ha).trans ?_)
  rw [mul_pow, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)
  have hc : D.card ≤ Fintype.card Y ^ b * m ^ b := by
    simp only [D, card_product, card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)
  exact_mod_cast hc

lemma all_miss [Fintype X] [Nonempty X] (m : ℕ) (P : X → Prop)
    {p : ℝ} (h : p ≤ pr P) :
    pr (fun w : Fin m → X => ∀ g, ¬P (w g)) ≤ exp (-(m * p)) := by
  have he : pr (fun w : Fin m → X => ∀ g, ¬P (w g)) = (pr fun x => ¬P x)^m := by
    simpa using pr_all (univ : Finset (Fin m)) (fun _ x => ¬P x)
  rw [he, ← mul_neg, exp_nat_mul]
  refine pow_le_pow_left₀ (pr_nonneg _) ?_ _
  rw [pr_not]
  linarith [add_one_le_exp (-p)]

abbrev Trial (q R r : ℕ) (K : Type) := (Fin R → Fin q) × Cube K r
abbrev Item (R : ℕ) (K : Type) := Fin R × ℕ × K

def Fit (q : ℕ) (S : Finset (Item R K)) : Prop :=
  (∀ x ∈ S, x.2.1 ≤ q) ∧ Quota S (fun x => x.2.1)

def lists (q R : ℕ) (K : Type) [Fintype K] : Finset (Finset (Item R K)) :=
  (univ ×ˢ (range (q+1) ×ˢ univ)).powerset.filter (Fit q)

lemma lists_iff [Fintype K] {S : Finset (Item R K)} : S ∈ lists q R K ↔ Fit q S := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_,h⟩⟩
  intro x hx
  exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le (h.1 x hx)), mem_univ _⟩⟩

lemma lists_count (q R : ℕ) (K : Type) [Fintype K] :
    #(lists q R K) ≤ (R * ((q+1) * Fintype.card K) + 1)^q := by
  let E := (univ : Finset (Fin R)) ×ˢ (range (q+1) ×ˢ (univ : Finset K))
  have he : E.card = R * ((q+1)*Fintype.card K) := by simp [E]
  rw [← he]
  refine (card_le_card ?_).trans (small_sets E q)
  intro S h
  have hs := lists_iff.mp h
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,quota_card hs.2 hs.1⟩

variable [Field K]

def Hit (S : Finset (Item R K)) (w : Trial q R r K) :=
  (∀ x ∈ S, vote x.2.1 (w.1 x.1)) ∧ #(cube w.2) = 2^r ∧
    ∀ y ∈ S.image (fun x => x.2.2), y ∉ cube w.2

def Miss [Fintype K] (w : Fin m → Trial q R r K) : Prop :=
  ∃ S ∈ lists q R K, ∀ g, ¬Hit S (w g)

def Thin (w : Fin m → Trial q R r K) : Prop :=
  ∃ u ∈ (univ : Finset (Fin m)) ×ˢ Icc 1 q, ¬Dense q u.2 (w u.1).1

def BadColors (b : ℕ) (w : Fin m → Trial q R r K) :=
  Rectangle b (fun g c => ¬vote 0 ((w g).1 c))

def BadValues (b : ℕ) (w : Fin m → Trial q R r K) :=
  Rectangle b (fun g y => y ∈ cube (w g).2)

variable [Fintype K] [NeZero q]

def WideAvoid (q r : ℕ) (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ Y : Finset K, Y.card ≤ q → 1 / (q : ℝ) ≤
    pr (fun a : Cube K r => #(cube a) = 2^r ∧ ∀ y ∈ Y, y ∉ cube a)

lemma hit_pr (hw : WideAvoid q r K) {S : Finset (Item R K)} (hs : Fit q S) :
    1 / (q : ℝ)^5 ≤ pr (fun w : Trial q R r K => Hit S w) := by
  unfold Hit
  rw [pr_and (fun u : Fin R → Fin q => ∀ x ∈ S, vote x.2.1 (u x.1))
    (fun a : Cube K r => #(cube a) = 2^r ∧ ∀ y ∈ S.image (fun x => x.2.2), y ∉ cube a),
    show (q : ℝ)^5 = (q : ℝ)^4 * q by ring, ← one_div_mul_one_div]
  exact mul_le_mul (quota_vote hs.2 hs.1 Prod.fst)
    (hw _ (card_image_le.trans (quota_card hs.2 hs.1))) (by positivity) (pr_nonneg _)

lemma miss_pr (m R : ℕ) (hw : WideAvoid q r K) :
    pr (fun w : Fin m → Trial q R r K => Miss w) ≤
      ((R : ℝ) * ((q+1) * Fintype.card K) + 1)^q * exp (-(m * (1 / (q : ℝ)^5))) := by
  unfold Miss
  refine (pr_exists_le (lists q R K) (fun S (w : Fin m → Trial q R r K) => ∀ g, ¬Hit S (w g))
    (fun S hs => all_miss m (Hit S) (hit_pr hw (lists_iff.mp hs)))).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast lists_count q R K) (exp_pos _).le

lemma thin_pr (m R r : ℕ) (K : Type) [Field K] [Fintype K]
    (hr : rate q 0 ≤ 1) (hl : 16 ≤ log q) :
    pr (fun w : Fin m → Trial q R r K => Thin w) ≤
      ((m : ℝ) * q) * exp (-(R / (q : ℝ))) := by
  let D := (univ : Finset (Fin m)) ×ˢ Icc 1 q
  have h (u : Fin m × ℕ) (_ : u ∈ D) :
      pr (fun w : Fin m → Trial q R r K => ¬Dense q u.2 (w u.1).1) ≤ exp (-(R / (q : ℝ))) := by
    rw [pr_at u.1 (fun w : Trial q R r K => ¬Dense q u.2 w.1),
      pr_fst (fun a => ¬Dense q u.2 a)]
    exact pr_thin _ _ _ ((rate_le (Nat.zero_le _)).trans hr) hl
  have hc : D.card = m*q := by simp [D,Nat.card_Icc]
  unfold Thin
  simpa only [hc, Nat.cast_mul] using pr_exists_le D
    (fun u (w : Fin m → Trial q R r K) => ¬Dense q u.2 (w u.1).1) h

lemma colors_pr (m R r b : ℕ) (K : Type) [Field K] [Fintype K] :
    pr (fun w : Fin m → Trial q R r K => BadColors b w) ≤
      ((R : ℝ) * m * rate q 0 ^ b)^b := by
  have h (U : Finset (Fin R)) (hu : U.card = b) :
      pr (fun v : Trial q R r K => ∀ c ∈ U, ¬vote 0 (v.1 c)) ≤ rate q 0 ^ b := by
    rw [pr_fst (fun a : Fin R → Fin q => ∀ c ∈ U, ¬vote 0 (a c)),
      pr_all U (fun _ v => ¬vote 0 v),
      prod_const,hu]
    exact pow_le_pow_left₀ (pr_nonneg _) ((missing_le q 0).trans (fraction_le _ _)) _
  simpa only [Fintype.card_fin, BadColors] using rectangle_pr m
    (fun v : Trial q R r K => fun c => ¬vote 0 (v.1 c)) b
    (pow_nonneg (rate_nonneg q 0) _) h

lemma values_pr (m R r b : ℕ) (K : Type) [Field K] [Fintype K] :
    pr (fun w : Fin m → Trial q R r K => BadValues (2^b) w) ≤
      ((Fintype.card K : ℝ) * m *
        (2^r * ((2^b : ℝ)^2 * (2^r)^2 / Fintype.card K)^b))^(2^b) := by
  refine rectangle_pr m (fun v : Trial q R r K => fun y => y ∈ cube v.2) _ (by positivity) ?_
  intro U hu
  rw [pr_snd (fun a => ∀ y ∈ U, y ∈ cube a)]
  simpa only [hu, Nat.cast_pow, Nat.cast_ofNat] using pr_contains U r hu.ge

end ShortRecords.Table
