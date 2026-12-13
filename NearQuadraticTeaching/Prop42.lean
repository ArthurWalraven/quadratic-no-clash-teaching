import NearQuadraticTeaching.Core

/-!
# Proposition 4.2: the VC dimension of the answer table

Outside the bad events, the answer table of the random tree has VC dimension at most
`A + O((k/A) log k)`; the bad events have total probability at most `1/4`.
-/

open Finset

namespace NQT

variable {k m : ℕ}

/-- The `A` elements of lowest value. -/
theorem exists_lowest {α : Type*} [DecidableEq α] (f : α → ℕ) (𝒮 : Finset α) (A : ℕ)
    (hA : A ≤ 𝒮.card) :
    ∃ 𝒜 ⊆ 𝒮, 𝒜.card = A ∧ ∀ a ∈ 𝒜, ∀ b ∈ 𝒮 \ 𝒜, f a ≤ f b := by
  induction A with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ A ih =>
    obtain ⟨𝒜, hsub, hc, hlow⟩ := ih (by omega)
    have hne : (𝒮 \ 𝒜).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hsub]
      omega
    obtain ⟨x, hx, hmin⟩ := exists_min_image (𝒮 \ 𝒜) f hne
    have hx' := mem_sdiff.1 hx
    refine ⟨insert x 𝒜, insert_subset hx'.1 hsub, by rw [card_insert_of_notMem hx'.2, hc], ?_⟩
    intro a ha b hb
    rw [mem_sdiff, mem_insert, not_or] at hb
    rcases mem_insert.1 ha with rfl | ha
    · exact hmin b (mem_sdiff.2 ⟨hb.1, hb.2.2⟩)
    · exact hlow a ha b (mem_sdiff.2 ⟨hb.1, hb.2.2⟩)

/-- For a column `f` of height at least `c`, the entry `Q_P(f)` only depends on the suffix of `P`
at the cut `c` (given that `P` does not jump at the level just below `c`). -/
theorem Qent_congr {T : Finset (Rec k m)} {P P' f : Rec k m} {c : ℕ} (hc : c ≤ Rec.ht f)
    (hPP : Rec.truncGe c P = Rec.truncGe c P')
    (hP : ∀ i : Fin k, (i : ℕ) + 1 = c → P i = none)
    (hP' : ∀ i : Fin k, (i : ℕ) + 1 = c → P' i = none) :
    Qent T P f → Qent T P' f := by
  have heq : ∀ i : Fin k, c ≤ (i : ℕ) → P i = P' i := by
    intro i hi
    have := congrFun hPP i
    simpa [Rec.truncGe_apply, hi] using this
  have h1 : ∀ i : Fin k, (i : ℕ) + 1 = Rec.ht f → P i = P' i := by
    intro i hi
    by_cases h : c ≤ (i : ℕ)
    · exact heq i h
    · rw [hP i (by omega), hP' i (by omega)]
  have h2 : Rec.merge (Rec.ht f) f P = Rec.merge (Rec.ht f) f P' := by
    funext i
    simp only [Rec.merge_apply]
    split_ifs with h
    · rfl
    · exact heq i (by omega)
  rintro ⟨a, b⟩
  exact ⟨fun i hi => by rw [← h1 i hi]; exact a i hi, by rw [← h2]; exact b⟩

/-- **Counting step of Proposition 4.2.**  Outside the bad events, if the answer table shatters
`A + p` columns, then the `N`-fold lists built from the `2^p` rows realizing the labelings of the
free columns have few prefixes, so they are counted by (4.3). -/
theorem shatter_count {A : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hA1 : 1 ≤ A) (hAk : A ≤ k)
    (ξ : Rec k m → Bool)
    (hgood : ∀ e, 173056 * k ^ 2 < e → e ≤ 2 * k ^ 3 → ξ ∉ BadSet A 13 e)
    (𝒮 : Finset (Rec k m)) (hsh : (Qcls (treeOf ξ)).Shatters 𝒮) (p : ℕ)
    (hcard : 𝒮.card = A + p) :
    (2 ^ p) ^ (k * A) ≤ (173056 * k ^ 2 + 1) *
      ((173056 * k ^ 2 + 1) * (k * m)) ^ (173056 * k ^ 2) * (173056 * k ^ 2 + 1) ^ (k * A) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T, T = treeOf ξ := ⟨_, rfl⟩
  rw [← hT] at hsh
  obtain ⟨𝒜, h𝒜sub, h𝒜card, hlow⟩ := exists_lowest Rec.ht 𝒮 A (by omega)
  have hmemS : ∀ w ∈ 𝒮, w ∈ T ∧ w ≠ Rec.emp := by
    intro w hw
    obtain ⟨u, hu, hSu⟩ := hsh (subset_refl 𝒮)
    obtain ⟨P, -, rfl⟩ := mem_image.1 hu
    have : w ∈ 𝒮 ∩ Qrow T P := by rw [hSu]; exact hw
    have := mem_Qrow.1 (mem_inter.1 this).2
    exact ⟨this.1, this.2.1⟩
  obtain ⟨Free, hFree⟩ : ∃ Free, Free = 𝒮 \ 𝒜 := ⟨_, rfl⟩
  have hFcard : Free.card = p := by
    rw [hFree, card_sdiff_of_subset h𝒜sub, hcard, h𝒜card]
    omega
  have hFmem : ∀ f ∈ Free, f ∈ 𝒮 ∧ f ∉ 𝒜 := fun f hf => by
    rw [hFree] at hf
    exact mem_sdiff.1 hf
  have hex : ∀ t : Finset (Rec k m), ∃ P : Rec k m, t ⊆ Free → 𝒮 ∩ Qrow T P = 𝒜 ∪ t := by
    intro t
    by_cases ht : t ⊆ Free
    · have hsub : 𝒜 ∪ t ⊆ 𝒮 := union_subset h𝒜sub fun f hf => (hFmem f (ht hf)).1
      obtain ⟨u, hu, hSu⟩ := hsh hsub
      obtain ⟨P, -, rfl⟩ := mem_image.1 hu
      exact ⟨P, fun _ => hSu⟩
    · exact ⟨Rec.emp, fun h => absurd h ht⟩
  choose P hP using hex
  have hPpos : ∀ t, t ⊆ Free → ∀ w ∈ 𝒜, Qent T (P t) w := by
    intro t ht w hw
    have : w ∈ 𝒮 ∩ Qrow T (P t) := by rw [hP t ht]; exact mem_union_left _ hw
    exact (mem_Qrow.1 (mem_inter.1 this).2).2.2
  have hPfree : ∀ t, t ⊆ Free → ∀ f ∈ Free, (f ∈ t ↔ Qent T (P t) f) := by
    intro t ht f hf
    have hf' := hFmem f hf
    constructor
    · intro hft
      have : f ∈ 𝒮 ∩ Qrow T (P t) := by rw [hP t ht]; exact mem_union_right _ hft
      exact (mem_Qrow.1 (mem_inter.1 this).2).2.2
    · intro hQ
      have : f ∈ 𝒮 ∩ Qrow T (P t) :=
        mem_inter.2 ⟨hf'.1, mem_Qrow.2 ⟨(hmemS f hf'.1).1, (hmemS f hf'.1).2, hQ⟩⟩
      rw [hP t ht] at this
      rcases mem_union.1 this with h | h
      · exact absurd h hf'.2
      · exact h
  obtain ⟨hs, hhs⟩ : ∃ hs, hs = 𝒜.sup Rec.ht := ⟨_, rfl⟩
  have h𝒜ne : 𝒜.Nonempty := card_pos.1 (by omega)
  obtain ⟨ws, hws, hwsh⟩ := exists_mem_eq_sup 𝒜 h𝒜ne Rec.ht
  have htop : ∀ t, t ⊆ Free → ∀ i : Fin k, (i : ℕ) + 1 = hs → P t i = none := by
    intro t ht i hi
    exact (hPpos t ht ws hws).1 i (by rw [← hwsh, ← hhs]; exact hi)
  have hFht : ∀ f ∈ Free, hs ≤ Rec.ht f := by
    intro f hf
    rw [hhs]
    refine Finset.sup_le fun a ha => hlow a ha f ?_
    rw [← hFree]
    exact hf
  have hσinj : ∀ t ∈ Free.powerset, ∀ t' ∈ Free.powerset,
      Rec.truncGe hs (P t) = Rec.truncGe hs (P t') → t = t' := by
    intro t ht t' ht' heq
    rw [mem_powerset] at ht ht'
    ext f
    constructor
    · intro hf
      have hfF := ht hf
      exact (hPfree t' ht' f hfF).2
        (Qent_congr (hFht f hfF) heq (htop t ht) (htop t' ht') ((hPfree t ht f hfF).1 hf))
    · intro hf
      have hfF := ht' hf
      exact (hPfree t ht f hfF).2
        (Qent_congr (hFht f hfF) heq.symm (htop t' ht') (htop t ht) ((hPfree t' ht' f hfF).1 hf))
  -- the injection into lists with few prefixes
  have hcount := card_lists_le (k := k) (m := m) hk hm (k * A) (173056 * k ^ 2)
  refine le_trans ?_ hcount
  have hcardpi : (Fintype.piFinset fun _ : Fin (k * A) => Free.powerset).card =
      (2 ^ p) ^ (k * A) := by
    rw [Fintype.card_piFinset, prod_const, card_powerset, hFcard, card_univ, Fintype.card_fin]
  rw [← hcardpi]
  apply card_le_card_of_injOn (fun φ a => Rec.truncGe hs (P (φ a)))
  · intro φ hφ
    rw [mem_coe, Fintype.mem_piFinset] at hφ
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    obtain ⟨ℛ, hℛ⟩ : ∃ ℛ, ℛ = (univ : Finset (Fin (k * A))).image fun a => P (φ a) := ⟨_, rfl⟩
    have hℛcard : ℛ.card ≤ k * A := by
      rw [hℛ]
      calc _ ≤ (univ : Finset (Fin (k * A))).card := card_image_le
        _ = k * A := by rw [card_univ, Fintype.card_fin]
    have hℛpos : ∀ Q ∈ ℛ, ∀ w ∈ 𝒜, Qent (treeOf ξ) Q w := by
      intro Q hQ w hw
      rw [hℛ] at hQ
      obtain ⟨a, -, rfl⟩ := mem_image.1 hQ
      rw [← hT]
      exact hPpos _ (mem_powerset.1 (hφ a)) w hw
    have hle : (prefSet ℛ hs).card ≤ 173056 * k ^ 2 := by
      by_contra hlt
      push Not at hlt
      rw [hhs] at hlt
      obtain ⟨e, he1, he2, he3⟩ := core hA1 hAk ξ 𝒜 ℛ h𝒜card
        (fun w hw => (hmemS w (h𝒜sub hw)).2) hℛcard hℛpos hlt
      exact hgood e he1 he2 he3
    refine le_trans (card_le_card ?_) hle
    intro u hu
    unfold pfx at hu
    rw [mem_erase, mem_image] at hu
    obtain ⟨hne, ⟨a, t⟩, hat, rfl⟩ := hu
    rw [mem_product, mem_range] at hat
    refine mem_prefSet.2 ⟨hne, P (φ a), ?_, t, by omega, rfl⟩
    rw [hℛ]
    exact mem_image.2 ⟨a, mem_univ _, rfl⟩
  · intro φ hφ φ' hφ' heq
    rw [mem_coe, Fintype.mem_piFinset] at hφ hφ'
    funext a
    exact hσinj _ (hφ a) _ (hφ' a) (congrFun heq a)

/-- The bound `p₀ = O((k/A) log k)` on the number of free columns. -/
def pBound (k A : ℕ) : ℕ := (Nat.log 2 k + 1) * (6 + 9 * 173056 * (k / A + 1))

theorem p_le_pBound {k A p : ℕ} (hk : 173057 ≤ k) (hA1 : 1 ≤ A)
    (h : (2 ^ p) ^ (k * A) ≤ (173056 * k ^ 2 + 1) *
      ((173056 * k ^ 2 + 1) * (k * k ^ 5)) ^ (173056 * k ^ 2) * (173056 * k ^ 2 + 1) ^ (k * A)) :
    p ≤ pBound k A := by
  obtain ⟨K, hK⟩ : ∃ K, K = 173056 * k ^ 2 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = k * A := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Nat.log 2 k + 1 := ⟨_, rfl⟩
  rw [← hK, ← hN] at h
  have hk2 : k < 2 ^ ℓ := by
    rw [hℓ]
    exact Nat.lt_pow_succ_log_self (by norm_num) k
  have hK1 : K + 1 ≤ k ^ 3 := by
    have h1 : k ^ 3 = k * k ^ 2 := by ring
    have h2 : 173057 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hk
    have h3 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have h1 : (K + 1) * (k * k ^ 5) ≤ k ^ 9 := by
    calc (K + 1) * (k * k ^ 5) ≤ k ^ 3 * (k * k ^ 5) := Nat.mul_le_mul_right _ hK1
      _ = k ^ 9 := by ring
  have hR : (K + 1) * ((K + 1) * (k * k ^ 5)) ^ K * (K + 1) ^ N ≤ k ^ (3 + 9 * K + 3 * N) := by
    calc _ ≤ k ^ 3 * (k ^ 9) ^ K * (k ^ 3) ^ N :=
          Nat.mul_le_mul (Nat.mul_le_mul hK1 (Nat.pow_le_pow_left h1 K))
            (Nat.pow_le_pow_left hK1 N)
      _ = k ^ (3 + 9 * K + 3 * N) := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  have hR2 : k ^ (3 + 9 * K + 3 * N) ≤ 2 ^ (ℓ * (3 + 9 * K + 3 * N)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hk2.le _
  have hL : (2 ^ p) ^ N = 2 ^ (p * N) := (pow_mul 2 p N).symm
  have hpN : p * N ≤ ℓ * (3 + 9 * K + 3 * N) := by
    have := (h.trans hR).trans hR2
    rw [hL] at this
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact Nat.mul_pos (by omega) hA1
  have hdiv : k ≤ A * (k / A + 1) := (Nat.lt_mul_div_succ k hA1).le
  have hKN : K ≤ 173056 * (k / A + 1) * N := by
    have : k * k ≤ k * (A * (k / A + 1)) := Nat.mul_le_mul_left _ hdiv
    calc K = 173056 * (k * k) := by rw [hK]; ring
      _ ≤ 173056 * (k * (A * (k / A + 1))) := Nat.mul_le_mul_left _ this
      _ = 173056 * (k / A + 1) * N := by rw [hN]; ring
  have hb : ℓ * (3 + 9 * K + 3 * N) ≤ pBound k A * N := by
    unfold pBound
    rw [← hℓ]
    calc ℓ * (3 + 9 * K + 3 * N) ≤ ℓ * (6 * N + 9 * (173056 * (k / A + 1) * N)) := by
          apply Nat.mul_le_mul_left
          omega
      _ = ℓ * (6 + 9 * 173056 * (k / A + 1)) * N := by ring
  exact Nat.le_of_mul_le_mul_right (hpN.trans hb) hN1

/-- **Proposition 4.2** (deterministic part): outside the bad events,
`VCdim(𝒬) ≤ A + O((k/A) log k)`. -/
theorem vcDim_Qcls_le {k A : ℕ} (hk : 173057 ≤ k) (hA1 : 1 ≤ A) (hAk : A ≤ k)
    (ξ : Rec k (k ^ 5) → Bool)
    (hgood : ∀ e, 173056 * k ^ 2 < e → e ≤ 2 * k ^ 3 → ξ ∉ BadSet A 13 e) :
    (Qcls (treeOf ξ)).vcDim ≤ A + pBound k A := by
  unfold Finset.vcDim
  rw [Finset.sup_le_iff]
  intro 𝒮 h𝒮
  rw [mem_shatterer] at h𝒮
  by_cases hc : 𝒮.card ≤ A
  · omega
  · have hcard : 𝒮.card = A + (𝒮.card - A) := by omega
    have h1 := shatter_count (by omega) (Nat.one_le_pow _ _ (by omega)) hA1 hAk ξ hgood 𝒮 h𝒮 _
      hcard
    have h2 := p_le_pBound hk hA1 h1
    omega

/-- **Proposition 4.2** (probabilistic part, Step 3): the bad events have total probability at
most `1/4`. -/
theorem prob_exists_bad_le {k A : ℕ} (hk : 173057 ≤ k) (hAk : A ≤ k) :
    prob (pbit k A) {ξ : Rec k (k ^ 5) → Bool |
      ∃ e, 173056 * k ^ 2 < e ∧ e ≤ 2 * k ^ 3 ∧ ξ ∈ BadSet A 13 e} ≤ 1 / 4 := by
  have hp := pbit_mem (m := k ^ 5) k A
  have hsub : {ξ : Rec k (k ^ 5) → Bool |
      ∃ e, 173056 * k ^ 2 < e ∧ e ≤ 2 * k ^ 3 ∧ ξ ∈ BadSet A 13 e} ⊆
      ⋃ e ∈ Finset.Ioc (173056 * k ^ 2) (2 * k ^ 3), BadSet A 13 e := by
    rintro ξ ⟨e, h1, h2, h3⟩
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨e, Finset.mem_Ioc.2 ⟨h1, h2⟩, h3⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hterm : ∀ e ∈ Finset.Ioc (173056 * k ^ 2) (2 * k ^ 3),
      prob (pbit k A) (BadSet (k := k) (m := k ^ 5) A 13 e) ≤ ((k : ℝ) ^ 4)⁻¹ := by
    intro e he
    rw [Finset.mem_Ioc] at he
    have h1 := prob_BadSet_le k A (m := k ^ 5) (c₁ := 13) e
    have hk5 : 1 ≤ k ^ 5 := Nat.one_le_pow _ _ (by omega)
    have hcount : ((k ^ 5 + 1) ^ k + 1) ^ A * ((e + 1) * (k * k ^ 5)) ^ e ≤ k ^ (11 * e) := by
      have ha : (k ^ 5 + 1) ^ k + 1 ≤ k ^ (6 * k) := by
        have h2 : (k ^ 5 + 1) ^ k + 1 ≤ 2 * (k ^ 5 + 1) ^ k := by
          have := Nat.one_le_pow k (k ^ 5 + 1) (by omega)
          omega
        have h3 : 2 * (k ^ 5 + 1) ^ k ≤ 2 ^ k * (k ^ 5 + 1) ^ k := by
          apply Nat.mul_le_mul_right
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h4 : 2 ^ k * (k ^ 5 + 1) ^ k = (2 * (k ^ 5 + 1)) ^ k := (mul_pow _ _ _).symm
        have h5 : 2 * (k ^ 5 + 1) ≤ k ^ 6 := by
          have e1 : k ^ 6 = k * k ^ 5 := by ring
          have e2 : 4 * k ^ 5 ≤ k * k ^ 5 := Nat.mul_le_mul_right _ (by omega)
          omega
        calc (k ^ 5 + 1) ^ k + 1 ≤ (2 * (k ^ 5 + 1)) ^ k := by omega
          _ ≤ (k ^ 6) ^ k := Nat.pow_le_pow_left h5 k
          _ = k ^ (6 * k) := (pow_mul _ _ _).symm
      have hb : ((k ^ 5 + 1) ^ k + 1) ^ A ≤ k ^ e := by
        calc ((k ^ 5 + 1) ^ k + 1) ^ A ≤ (k ^ (6 * k)) ^ A := Nat.pow_le_pow_left ha A
          _ = k ^ (6 * k * A) := (pow_mul _ _ _).symm
          _ ≤ k ^ e := by
              apply Nat.pow_le_pow_right (by omega)
              have e1 : k * A ≤ k * k := Nat.mul_le_mul_left _ hAk
              have e2 : k * k = k ^ 2 := by ring
              have e3 : 6 * k * A = 6 * (k * A) := by ring
              omega
      have hc : (e + 1) * (k * k ^ 5) ≤ k ^ 10 := by
        have h2 : e + 1 ≤ k ^ 4 := by
          have e1 : k ^ 4 = k * k ^ 3 := by ring
          have e2 : 3 * k ^ 3 ≤ k * k ^ 3 := Nat.mul_le_mul_right _ (by omega)
          have e3 : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ (by omega)
          omega
        calc (e + 1) * (k * k ^ 5) ≤ k ^ 4 * (k * k ^ 5) := Nat.mul_le_mul_right _ h2
          _ = k ^ 10 := by ring
      calc ((k ^ 5 + 1) ^ k + 1) ^ A * ((e + 1) * (k * k ^ 5)) ^ e
          ≤ k ^ e * (k ^ 10) ^ e := Nat.mul_le_mul hb (Nat.pow_le_pow_left hc e)
        _ = k ^ (11 * e) := by
            rw [← pow_mul, ← pow_add]
            congr 1
            ring
    have hexp : Real.exp (-(13 * (e : ℝ) * Real.log k)) = ((k : ℝ) ^ (13 * e))⁻¹ := by
      rw [Real.exp_neg]
      congr 1
      have : (13 : ℝ) * e * Real.log k = ((13 * e : ℕ) : ℝ) * Real.log k := by
        push_cast
        ring
      rw [this, Real.exp_nat_mul, Real.exp_log hkR]
    have hsplit : (k : ℝ) ^ (13 * e) = (k : ℝ) ^ (11 * e) * (k : ℝ) ^ (2 * e) := by
      rw [← pow_add]
      congr 1
      ring
    calc prob (pbit k A) (BadSet (k := k) (m := k ^ 5) A 13 e)
        ≤ (((((k ^ 5 + 1) ^ k + 1) ^ A * ((e + 1) * (k * k ^ 5)) ^ e : ℕ)) : ℝ) *
          Real.exp (-(13 * (e : ℝ) * Real.log k)) := h1
      _ ≤ ((k ^ (11 * e) : ℕ) : ℝ) * ((k : ℝ) ^ (13 * e))⁻¹ := by
          rw [hexp]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (by positivity)
      _ = ((k : ℝ) ^ (2 * e))⁻¹ := by
          push_cast
          rw [hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hkR.ne'), one_mul]
      _ ≤ ((k : ℝ) ^ 4)⁻¹ := by
          apply inv_anti₀ (by positivity)
          have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
          exact pow_le_pow_right₀ hk1R (by omega)
  have hcardI : ((Finset.Ioc (173056 * k ^ 2) (2 * k ^ 3)).card : ℝ) ≤ 2 * (k : ℝ) ^ 3 := by
    rw [Nat.card_Ioc]
    have : 2 * k ^ 3 - 173056 * k ^ 2 ≤ 2 * k ^ 3 := Nat.sub_le _ _
    exact_mod_cast this
  calc prob (pbit k A) {ξ : Rec k (k ^ 5) → Bool |
        ∃ e, 173056 * k ^ 2 < e ∧ e ≤ 2 * k ^ 3 ∧ ξ ∈ BadSet A 13 e}
      ≤ prob (pbit k A) (⋃ e ∈ Finset.Ioc (173056 * k ^ 2) (2 * k ^ 3),
          BadSet (k := k) (m := k ^ 5) A 13 e) := prob_mono hp hsub
    _ ≤ ∑ e ∈ Finset.Ioc (173056 * k ^ 2) (2 * k ^ 3),
          prob (pbit k A) (BadSet (k := k) (m := k ^ 5) A 13 e) := prob_iUnion_le hp _ _
    _ ≤ ∑ _e ∈ Finset.Ioc (173056 * k ^ 2) (2 * k ^ 3), ((k : ℝ) ^ 4)⁻¹ := sum_le_sum hterm
    _ = ((Finset.Ioc (173056 * k ^ 2) (2 * k ^ 3)).card : ℝ) * ((k : ℝ) ^ 4)⁻¹ := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * (k : ℝ) ^ 3 * ((k : ℝ) ^ 4)⁻¹ :=
        mul_le_mul_of_nonneg_right hcardI (by positivity)
    _ = 2 / k := by
        field_simp
    _ ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hkR (by norm_num)]
        have : (173057 : ℝ) ≤ k := by exact_mod_cast hk
        linarith

/-- **Proposition 4.2**: with probability at least `3/4`,
`VCdim(𝒬) ≤ A + O((k/A) log k)`. -/
theorem prob_vc_large_le {k A : ℕ} (hk : 173057 ≤ k) (hA1 : 1 ≤ A) (hAk : A ≤ k) :
    prob (pbit k A) {ξ : Rec k (k ^ 5) → Bool |
      A + pBound k A < (Qcls (treeOf ξ)).vcDim} ≤ 1 / 4 := by
  refine le_trans (prob_mono (pbit_mem k A) ?_) (prob_exists_bad_le hk hAk)
  intro ξ hξ
  by_contra hno
  have hgood : ∀ e, 173056 * k ^ 2 < e → e ≤ 2 * k ^ 3 → ξ ∉ BadSet A 13 e :=
    fun e h1 h2 h3 => hno ⟨e, h1, h2, h3⟩
  have := vcDim_Qcls_le hk hA1 hAk ξ hgood
  exact absurd hξ (not_lt.2 this)

end NQT
