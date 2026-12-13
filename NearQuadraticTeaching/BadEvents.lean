import NearQuadraticTeaching.Construction
import NearQuadraticTeaching.RandomTree
import NearQuadraticTeaching.Counting
import NearQuadraticTeaching.Windows
import NearQuadraticTeaching.Finite

/-!
# Section 4.2: prefix sets, required bits and the bad events

For a set `ℛ` of rows of the answer table and a cut `c`, `prefSet ℛ c` is the set `U` of (4.2):
the nonempty prefixes of the suffixes `P_{≥ c}`, `P ∈ ℛ`.  If all rows of `ℛ` are positive on a set
`cols` of columns, then all the bits `ξ_{w u}` of (4.4) must be one; `bitsOf cols U` is this set of
bits.  The bad event `BadSet A c₁ e` says that for some formal choice of at most `A` columns and of
a prefix-closed set `U` with `e` elements, all these bits are one although their total exponent is
at least `c₁ e`.
-/

open Finset

namespace NQT

variable {k m : ℕ}

/-- `U(ℛ, c)`: the nonempty windows `P_{[c,t)}` of the rows `P ∈ ℛ`. -/
def prefSet (ℛ : Finset (Rec k m)) (c : ℕ) : Finset (Rec k m) :=
  ((ℛ ×ˢ range (k + 1)).image fun p : Rec k m × ℕ => Rec.win c p.2 p.1).erase Rec.emp

theorem mem_prefSet {ℛ : Finset (Rec k m)} {c : ℕ} {u : Rec k m} :
    u ∈ prefSet ℛ c ↔ u ≠ Rec.emp ∧ ∃ P ∈ ℛ, ∃ t, t ≤ k ∧ Rec.win c t P = u := by
  unfold prefSet
  rw [mem_erase, mem_image]
  constructor
  · rintro ⟨hne, ⟨P, t⟩, hp, rfl⟩
    rw [mem_product, mem_range] at hp
    exact ⟨hne, P, hp.1, t, by omega, rfl⟩
  · rintro ⟨hne, P, hP, t, ht, rfl⟩
    exact ⟨hne, (P, t), by rw [mem_product, mem_range]; exact ⟨hP, by omega⟩, rfl⟩

theorem prefClosed_prefSet (ℛ : Finset (Rec k m)) (c : ℕ) : PrefClosed (prefSet ℛ c) := by
  refine ⟨fun h => (mem_prefSet.1 h).1 rfl, fun u hu t => ?_⟩
  obtain ⟨-, P, hP, s, hs, rfl⟩ := mem_prefSet.1 hu
  by_cases he : Rec.truncLt t (Rec.win c s P) = Rec.emp
  · exact Or.inl he
  · refine Or.inr (mem_prefSet.2 ⟨he, P, hP, min t s, by omega, ?_⟩)
    rw [Rec.truncLt_win]

theorem card_prefSet_mono (ℛ : Finset (Rec k m)) {c c' : ℕ} (h : c ≤ c') :
    (prefSet ℛ c').card ≤ (prefSet ℛ c).card := by
  classical
  have hsub : prefSet ℛ c' ⊆ (prefSet ℛ c).image (Rec.truncGe c') := by
    intro u hu
    obtain ⟨hne, P, hP, t, ht, rfl⟩ := mem_prefSet.1 hu
    rw [mem_image]
    refine ⟨Rec.win c t P, mem_prefSet.2 ⟨?_, P, hP, t, ht, rfl⟩, Rec.truncGe_win h t P⟩
    intro he
    apply hne
    rw [← Rec.truncGe_win h t P, he]
    funext i
    simp
  exact (card_le_card hsub).trans card_image_le

theorem card_prefSet_le (ℛ : Finset (Rec k m)) (c : ℕ) :
    (prefSet ℛ c).card ≤ ℛ.card * (k + 1) := by
  unfold prefSet
  calc _ ≤ ((ℛ ×ˢ range (k + 1)).image fun p : Rec k m × ℕ => Rec.win c p.2 p.1).card :=
        card_le_card (erase_subset _ _)
    _ ≤ (ℛ ×ˢ range (k + 1)).card := card_image_le
    _ = ℛ.card * (k + 1) := by rw [card_product, card_range]

/-- The bits `ξ_{w u}` of (4.4): `w` ranges over the columns and `u` over the nonempty suffixes at
the cut `ht w` of the elements of `U`. -/
def bitsOf (cols U : Finset (Rec k m)) : Finset (Rec k m) :=
  ((cols ×ˢ U).filter fun p => Rec.truncGe (Rec.ht p.1) p.2 ≠ Rec.emp).image
    fun p => Rec.merge (Rec.ht p.1) p.1 p.2

theorem mem_bitsOf {cols U : Finset (Rec k m)} {v : Rec k m} :
    v ∈ bitsOf cols U ↔ ∃ w ∈ cols, ∃ u ∈ U, Rec.truncGe (Rec.ht w) u ≠ Rec.emp ∧
      Rec.merge (Rec.ht w) w u = v := by
  unfold bitsOf
  rw [mem_image]
  constructor
  · rintro ⟨⟨w, u⟩, hp, rfl⟩
    rw [mem_filter, mem_product] at hp
    exact ⟨w, hp.1.1, u, hp.1.2, hp.2, rfl⟩
  · rintro ⟨w, hw, u, hu, hne, rfl⟩
    exact ⟨(w, u), by rw [mem_filter, mem_product]; exact ⟨⟨hw, hu⟩, hne⟩, rfl⟩

/-- The bad event for prefix sets of size `e`. -/
def BadSet (A : ℕ) (c₁ : ℝ) (e : ℕ) : Set (Rec k m → Bool) :=
  {ξ | ∃ cols U : Finset (Rec k m), cols.card ≤ A ∧ PrefClosed U ∧ U.card = e ∧
      c₁ * e ≤ ∑ v ∈ bitsOf cols U, lam A (Rec.gap v) ∧ ∀ v ∈ bitsOf cols U, ξ v = true}

theorem card_Rec (k m : ℕ) : Fintype.card (Rec k m) = (m + 1) ^ k := by
  simp [Rec]

/-- Union bound for the bad event. -/
theorem prob_BadSet_le (k A : ℕ) {m : ℕ} {c₁ : ℝ} (e : ℕ) :
    prob (pbit k A) (BadSet (k := k) (m := m) A c₁ e) ≤
      ((((m + 1) ^ k + 1) ^ A * ((e + 1) * (k * m)) ^ e : ℕ) : ℝ) *
        Real.exp (-(c₁ * e * Real.log k)) := by
  classical
  set 𝔉 : Finset (Finset (Rec k m) × Finset (Rec k m)) :=
    (((univ.filter fun F : Finset (Rec k m) => F.card ≤ A) ×ˢ
      (univ.filter fun U : Finset (Rec k m) => PrefClosed U ∧ U.card = e)).filter
        fun p => c₁ * e ≤ ∑ v ∈ bitsOf p.1 p.2, lam A (Rec.gap v)) with h𝔉
  have hsub : BadSet (k := k) (m := m) A c₁ e ⊆
      ⋃ p ∈ 𝔉, {ξ : Rec k m → Bool | ∀ v ∈ bitsOf p.1 p.2, ξ v = true} := by
    rintro ξ ⟨cols, U, hc, hU, hUe, hsum, hall⟩
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨(cols, U), ?_, hall⟩
    rw [h𝔉, mem_filter, mem_product, mem_filter, mem_filter]
    exact ⟨⟨⟨mem_univ _, hc⟩, mem_univ _, hU, hUe⟩, hsum⟩
  have hp := pbit_mem (m := m) k A
  have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_natCast_nonneg k
  calc prob (pbit k A) (BadSet (k := k) (m := m) A c₁ e)
      ≤ prob (pbit k A) (⋃ p ∈ 𝔉, {ξ : Rec k m → Bool | ∀ v ∈ bitsOf p.1 p.2, ξ v = true}) :=
        prob_mono hp hsub
    _ ≤ ∑ p ∈ 𝔉, prob (pbit k A) {ξ : Rec k m → Bool | ∀ v ∈ bitsOf p.1 p.2, ξ v = true} :=
        prob_iUnion_le hp _ _
    _ ≤ ∑ _p ∈ 𝔉, Real.exp (-(c₁ * e * Real.log k)) := by
        refine sum_le_sum fun p hp' => ?_
        rw [prob_all_true, prod_pbit, Real.exp_le_exp, neg_le_neg_iff]
        rw [h𝔉, mem_filter] at hp'
        exact mul_le_mul_of_nonneg_right hp'.2 hlog
    _ = (𝔉.card : ℝ) * Real.exp (-(c₁ * e * Real.log k)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h1 : 𝔉.card ≤ ((univ.filter fun F : Finset (Rec k m) => F.card ≤ A) ×ˢ
            (univ.filter fun U : Finset (Rec k m) => PrefClosed U ∧ U.card = e)).card :=
          card_le_card (filter_subset _ _)
        rw [card_product] at h1
        have h2 := card_filter_card_le (α := Rec k m) A
        rw [card_Rec] at h2
        have h3 := card_prefClosed_le (k := k) (m := m) e
        exact_mod_cast h1.trans (Nat.mul_le_mul h2 h3)

end NQT
