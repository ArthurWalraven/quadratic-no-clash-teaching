import MutualTests.Padding
import MutualTests.Trace
import TeachingOrders.Main

/-!
# Short test assignments force cliques

For each sufficiently large exact VC dimension one teaching cost works
simultaneously for all tolerances. The tests need only be short on the
particular dense subset in which a clique is sought.
-/

open Finset NQT Filter

namespace MutualTests

variable {α : Type*} [DecidableEq α]

/-- Every dense subset has a clique whenever the tests are
short on that subset. No bound is imposed outside it. -/
def DenseCliques (C : Finset (Finset α)) (t r : ℕ) (δ : ℝ) : Prop :=
  ∀ (tests : Finset α → Finset α) (S : Finset (Finset α)), S ⊆ C →
    (∀ x ∈ S, (tests x).card < r) → δ * C.card < (S.card : ℝ) →
    Clique t (Agrees tests) (fun x => x ∈ S)

theorem Forces.dense {C : Finset (Finset α)} {t r B E : ℕ} (h : Forces C t r B E)
    {δ : ℝ} (hδ : 0 < δ) (hB : (E : ℝ) / δ < B) : DenseCliques C t r δ := by
  intro tests S hs hshort hsize
  by_contra hn
  have hc : (0 : ℝ) < C.card := by exact_mod_cast h.nonempty.card_pos
  have he : (B : ℝ) * S.card ≤ (E : ℝ) * C.card := by
    exact_mod_cast h.small tests S hs hshort hn
  have h₁ := mul_lt_mul_of_pos_right ((div_lt_iff₀ hδ).1 hB) hc
  have h₂ := mul_le_mul_of_nonneg_left hsize.le (Nat.cast_nonneg (α := ℝ) B)
  nlinarith only [he, h₁, h₂]

/-- One of the finitely many padding sizes works for arbitrarily large
seed sizes, hence for arbitrarily small tolerances. -/
theorem fixed_padding {k m d : ℕ} {T : Finset (Rec k m)}
    (hT : IsRecTree T) (hE : ExtHyp T) (hvc : 64 * ((Qcls T).vcDim + 1) ≤ d) :
    ∃ s : Fin (d + 1), ∃ᶠ B : ℕ in atTop,
      ∃ (n : ℕ) (C : Finset (Finset (Fin n))),
        C.vcDim = d ∧ ∀ t, Forces C t (k + 1 + s.val) B (t * (1 + k * m + s.val)) := by
  rw [← frequently_exists, frequently_atTop]
  intro b
  let σ : Params := ⟨b + 2, by omega⟩
  have hσ : b ≤ σ.B := Nat.le_add_right b 2
  have hv : (cls σ T k).vcDim ≤ d := (vcDim_cls_le hT le_rfl).trans hvc
  let s : Fin (d + 1) := ⟨d - (cls σ T k).vcDim, by omega⟩
  obtain ⟨n, C, hC, hr⟩ := Forces.pad (fun t => forces_cls σ t hT hE le_rfl) σ.two_le s.val
  refine ⟨σ.B, hσ, s, n, C, ?_, hr⟩
  rw [hC]
  exact Nat.add_sub_of_le hv

private theorem rescale {d e : ℕ} (he : 3 ≤ e) (h₁ : e ≤ d) (h₂ : d ≤ 128 * e) :
    1 / (2 * Cthree * 128 ^ 2) * (d : ℝ) ^ 2 / Real.log d ≤
      1 / (2 * Cthree) * (e : ℝ) ^ 2 / Real.log e := by
  have hc : 0 < Cthree := by unfold Cthree; positivity
  have he' : (1 : ℝ) < e := by exact_mod_cast (by omega : 1 < e)
  have he₀ : (0 : ℝ) < e := by linarith
  have hlog := Real.log_le_log he₀ (Nat.cast_le.2 h₁)
  have hd : (d : ℝ) ≤ 128 * e := by exact_mod_cast h₂
  apply div_le_div₀ (by positivity) _ (Real.log_pos he') hlog
  calc
    _ ≤ 1 / (2 * Cthree * 128 ^ 2) * (128 * (e : ℝ)) ^ 2 := by gcongr
    _ = _ := by ring

theorem scaled_height :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ k : ℕ, 173057 ≤ k ∧
      64 * (cutoff k + pBound k (cutoff k) + 2) ≤ d ∧
      c * (d : ℝ) ^ 2 / Real.log d ≤ (k : ℝ) + 1 := by
  refine ⟨1 / (2 * Cthree * 128 ^ 2), by unfold Cthree; positivity,
    64 * (⌈2 * Cthree * 173058⌉₊ + 3), fun d hd => ?_⟩
  let e := d / 64
  have he : ⌈2 * Cthree * 173058⌉₊ + 3 ≤ e := by unfold e; omega
  have hs : 3 ≤ e := by omega
  have h₁ : e ≤ d := Nat.div_le_self _ _
  have h₂ : d ≤ 128 * e := by unfold e at *; omega
  obtain ⟨k, hk, hv, hl⟩ := TeachingOrders.choose_height he
  exact ⟨k, hk, by unfold e at *; omega, (rescale hs h₁ h₂).trans hl⟩

/-- The same cost `r` works for every positive tolerance and every requested
clique size `t+1`. Every row has full teaching cost `r`. Whenever fewer
than `r` tests are assigned on a dense subset, it contains `t+1` rows
mutually agreeing on all their tests. -/
theorem forced_cliques :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ r : ℕ,
      c * (d : ℝ) ^ 2 / Real.log d ≤ r ∧
      ∀ (t : ℕ) (δ : ℝ), 0 < δ → ∃ (n : ℕ) (C : Finset (Finset (Fin n))),
        C.Nonempty ∧ C.vcDim = d ∧ (∀ x ∈ C, teachingDim C x = r) ∧ DenseCliques C t r δ := by
  obtain ⟨c, hc, d₀, hscale⟩ := scaled_height
  refine ⟨c, hc, d₀, fun d hd => ?_⟩
  obtain ⟨k, hk, hv, hl⟩ := hscale d hd
  obtain ⟨T, hT, hE, hvc⟩ := exists_good_tree hk
  have hbound : 64 * ((Qcls T).vcDim + 1) ≤ d := by omega
  obtain ⟨s, hpad⟩ := fixed_padding hT hE hbound
  refine ⟨k + 1 + s.val, hl.trans ?_, ?_⟩
  · push_cast
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  intro t δ hδ
  let E := t * (1 + k * k ^ 5 + s.val)
  obtain ⟨b, hb⟩ := exists_nat_gt ((E : ℝ) / δ)
  obtain ⟨B, hB, n, C, hC, h⟩ := frequently_atTop.1 hpad b
  exact ⟨n, C, (h t).nonempty, hC, (h t).full,
    (h t).dense hδ (hb.trans_le (Nat.cast_le.2 hB))⟩

end MutualTests
