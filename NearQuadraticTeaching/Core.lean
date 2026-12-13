import NearQuadraticTeaching.BadEvents

/-!
# Section 4.2: the deterministic core of Proposition 4.2

If a set `ℛ` of at most `N = kA` rows of the answer table is positive on `A` columns `𝒜` and has
more than `C² k²` distinct nonempty prefixes at the highest cut, then one of the bad events occurs
(Steps 1 and 2 of the proof of Proposition 4.2).
-/

open Finset

namespace NQT

variable {k m : ℕ}

namespace Rec

theorem merge_truncGe (t : ℕ) (w u : Rec k m) : merge t w (truncGe t u) = merge t w u := by
  funext i
  simp only [merge_apply, truncGe_apply]
  by_cases h : (i : ℕ) < t
  · simp [h]
  · simp [h, Nat.le_of_not_lt h]

/-- Among the prefixes of one word, a strictly lower prefix is below the parent of a higher one. -/
theorem ht_le_ht_par_of_lt {Z : Rec k m} {t₁ t₂ : ℕ}
    (h : ht (truncLt t₁ Z) < ht (truncLt t₂ Z)) :
    ht (truncLt t₁ Z) ≤ ht (par (truncLt t₂ Z)) := by
  have h2 := ht_truncLt_le t₂ Z
  have e : truncLt (ht (truncLt t₁ Z)) (par (truncLt t₂ Z)) = truncLt t₁ Z := by
    unfold par
    rw [truncLt_truncLt, truncLt_truncLt]
    have : min (min (ht (truncLt t₁ Z)) (ht (truncLt t₂ Z) - 1)) t₂ = ht (truncLt t₁ Z) := by
      omega
    rw [this, truncLt_ht_truncLt]
  calc ht (truncLt t₁ Z) = ht (truncLt (ht (truncLt t₁ Z)) (par (truncLt t₂ Z))) := by rw [e]
    _ ≤ ht (par (truncLt t₂ Z)) := ht_truncLt_le_ht _ _

theorem truncLt_eq_of_ht_eq {Z : Rec k m} {t₁ t₂ : ℕ}
    (h : ht (truncLt t₁ Z) = ht (truncLt t₂ Z)) : truncLt t₁ Z = truncLt t₂ Z := by
  rw [← truncLt_ht_truncLt t₁ Z, ← truncLt_ht_truncLt t₂ Z, h]

end Rec

/-- All the windows of a single row `P` at the cut `b`. -/
def winSet (P : Rec k m) (b : ℕ) : Finset (Rec k m) :=
  (range (k + 1)).image fun t => Rec.win b t P

theorem prefSet_subset_biUnion (ℛ : Finset (Rec k m)) (b : ℕ) :
    prefSet ℛ b ⊆ ℛ.biUnion fun P => winSet P b := by
  intro u hu
  obtain ⟨-, P, hP, t, ht, rfl⟩ := mem_prefSet.1 hu
  rw [mem_biUnion]
  exact ⟨P, hP, mem_image.2 ⟨t, mem_range.2 (by omega), rfl⟩⟩

/-- Each row contributes at most one single-letter prefix. -/
theorem card_singles_le (ℛ : Finset (Rec k m)) (b : ℕ) :
    ((prefSet ℛ b).filter fun u => Rec.par u = Rec.emp).card ≤ ℛ.card := by
  classical
  have hsub : ((prefSet ℛ b).filter fun u => Rec.par u = Rec.emp) ⊆
      ℛ.biUnion fun P => (winSet P b).filter fun u => u ≠ Rec.emp ∧ Rec.par u = Rec.emp := by
    intro u hu
    rw [mem_filter] at hu
    obtain ⟨hne, P, hP, t, ht, rfl⟩ := mem_prefSet.1 hu.1
    rw [mem_biUnion]
    exact ⟨P, hP, mem_filter.2 ⟨mem_image.2 ⟨t, mem_range.2 (by omega), rfl⟩, hne, hu.2⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rw [Finset.card_eq_sum_ones ℛ]
  refine sum_le_sum fun P _ => ?_
  rw [Finset.card_le_one]
  have key : ∀ t₁ t₂ : ℕ, t₁ ≤ t₂ → Rec.win b t₁ P ≠ Rec.emp →
      Rec.par (Rec.win b t₂ P) = Rec.emp → Rec.win b t₁ P = Rec.win b t₂ P := by
    intro t₁ t₂ h12 hne hp
    have e : Rec.truncLt t₁ (Rec.win b t₂ P) = Rec.win b t₁ P := by
      rw [Rec.truncLt_win, min_eq_left h12]
    rw [← e] at hne ⊢
    exact Rec.truncLt_eq_self_of_par_emp hp hne
  intro u₁ hu₁ u₂ hu₂
  rw [mem_filter] at hu₁ hu₂
  obtain ⟨t₁, -, rfl⟩ := mem_image.1 hu₁.1
  obtain ⟨t₂, -, rfl⟩ := mem_image.1 hu₂.1
  rcases le_total t₁ t₂ with h | h
  · exact key t₁ t₂ h hu₁.2.1 hu₂.2.2
  · exact (key t₂ t₁ h hu₂.2.1 hu₁.2.2).symm

/-- The last gaps of the prefixes of one word telescope: at most `k / (q + 1)` of them exceed
`q`. -/
theorem card_long_winSet (P : Rec k m) (b q : ℕ) :
    ((winSet P b).filter fun u => Rec.par u ≠ Rec.emp ∧ q < Rec.gap u).card * (q + 1) ≤ k := by
  classical
  set L := (winSet P b).filter fun u => Rec.par u ≠ Rec.emp ∧ q < Rec.gap u with hL
  have hdisj : (L : Set (Rec k m)).PairwiseDisjoint
      fun u => Finset.Ico (Rec.ht (Rec.par u)) (Rec.ht u) := by
    have key : ∀ t₁ t₂ : ℕ,
        Rec.ht (Rec.win b t₁ P) < Rec.ht (Rec.win b t₂ P) →
        Disjoint (Finset.Ico (Rec.ht (Rec.par (Rec.win b t₁ P))) (Rec.ht (Rec.win b t₁ P)))
          (Finset.Ico (Rec.ht (Rec.par (Rec.win b t₂ P))) (Rec.ht (Rec.win b t₂ P))) := by
      intro t₁ t₂ hlt
      have := Rec.ht_le_ht_par_of_lt (Z := Rec.truncGe b P) (t₁ := t₁) (t₂ := t₂) hlt
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_Ico] at hx₁ hx₂
      have h1 : Rec.ht (Rec.win b t₁ P) ≤ Rec.ht (Rec.par (Rec.win b t₂ P)) := this
      omega
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Finset.mem_coe, hL, mem_filter] at hu₁ hu₂
    obtain ⟨t₁, -, rfl⟩ := mem_image.1 hu₁.1
    obtain ⟨t₂, -, rfl⟩ := mem_image.1 hu₂.1
    rcases lt_trichotomy (Rec.ht (Rec.win b t₁ P)) (Rec.ht (Rec.win b t₂ P)) with h | h | h
    · exact key t₁ t₂ h
    · exact absurd (Rec.truncLt_eq_of_ht_eq (Z := Rec.truncGe b P) h) hne
    · exact (key t₂ t₁ h).symm
  have hcard : L.card * (q + 1) ≤
      (L.biUnion fun u => Finset.Ico (Rec.ht (Rec.par u)) (Rec.ht u)).card := by
    rw [Finset.card_biUnion hdisj, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun u hu => ?_
    rw [hL, mem_filter] at hu
    rw [Nat.card_Ico, ← Rec.gap_eq hu.2.1]
    exact hu.2.2
  refine hcard.trans ?_
  calc _ ≤ (range k).card := by
        apply card_le_card
        intro x hx
        obtain ⟨u, -, hxu⟩ := mem_biUnion.1 hx
        rw [Finset.mem_Ico] at hxu
        exact mem_range.2 (lt_of_lt_of_le hxu.2 (Rec.ht_le_k u))
    _ = k := card_range k

theorem card_long_mul_le (ℛ : Finset (Rec k m)) (b q : ℕ) :
    ((prefSet ℛ b).filter fun u => Rec.par u ≠ Rec.emp ∧ q < Rec.gap u).card * (q + 1) ≤
      ℛ.card * k := by
  classical
  have hsub : ((prefSet ℛ b).filter fun u => Rec.par u ≠ Rec.emp ∧ q < Rec.gap u) ⊆
      ℛ.biUnion fun P => (winSet P b).filter fun u => Rec.par u ≠ Rec.emp ∧ q < Rec.gap u := by
    intro u hu
    rw [mem_filter] at hu
    obtain ⟨P, hP, hu'⟩ := mem_biUnion.1 (prefSet_subset_biUnion ℛ b hu.1)
    exact mem_biUnion.2 ⟨P, hP, mem_filter.2 ⟨hu', hu.2⟩⟩
  calc _ ≤ (∑ P ∈ ℛ, ((winSet P b).filter
          fun u => Rec.par u ≠ Rec.emp ∧ q < Rec.gap u).card) * (q + 1) :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ P ∈ ℛ, ((winSet P b).filter
          fun u => Rec.par u ≠ Rec.emp ∧ q < Rec.gap u).card * (q + 1) := Finset.sum_mul _ _ _
    _ ≤ ∑ _P ∈ ℛ, k := sum_le_sum fun P _ => card_long_winSet P b q
    _ = ℛ.card * k := by rw [Finset.sum_const, smul_eq_mul]

/-- Most prefixes have length at least two and a short last gap. -/
theorem card_good_ge (ℛ : Finset (Rec k m)) (b q N M : ℕ) (hℛ : ℛ.card ≤ N) (h4N : 4 * N ≤ M)
    (hq : 4 * N * k < M * (q + 1)) (hM : M ≤ (prefSet ℛ b).card) :
    M ≤ 2 * ((prefSet ℛ b).filter fun u => Rec.par u ≠ Rec.emp ∧ Rec.gap u ≤ q).card := by
  classical
  set S₁ := (prefSet ℛ b).filter fun u => Rec.par u = Rec.emp
  set S₂ := (prefSet ℛ b).filter fun u => Rec.par u ≠ Rec.emp ∧ q < Rec.gap u
  set G := (prefSet ℛ b).filter fun u => Rec.par u ≠ Rec.emp ∧ Rec.gap u ≤ q
  have hsub : prefSet ℛ b ⊆ S₁ ∪ S₂ ∪ G := by
    intro u hu
    simp only [mem_union, mem_filter, S₁, S₂, G]
    by_cases h1 : Rec.par u = Rec.emp
    · exact Or.inl (Or.inl ⟨hu, h1⟩)
    · by_cases h2 : q < Rec.gap u
      · exact Or.inl (Or.inr ⟨hu, h1, h2⟩)
      · exact Or.inr ⟨hu, h1, by omega⟩
  have hc : (prefSet ℛ b).card ≤ S₁.card + S₂.card + G.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have h1 : S₁.card ≤ N := (card_singles_le ℛ b).trans hℛ
  have h2 : S₂.card * (q + 1) ≤ N * k :=
    (card_long_mul_le ℛ b q).trans (Nat.mul_le_mul_right k hℛ)
  have h3 : 4 * S₂.card < M := by
    by_contra hge
    push Not at hge
    have : M * (q + 1) ≤ 4 * S₂.card * (q + 1) := Nat.mul_le_mul_right _ hge
    nlinarith
  omega

/-- If the rows of a set are positive on a column `w`, the bit `ξ_{w u}` is one for every prefix
`u` of the suffix at any cut `c ≤ ht w` that reaches above `w`. -/
theorem bit_true {ξ : Rec k m → Bool} {P w : Rec k m} (hw : w ≠ Rec.emp)
    (hQ : Qent (treeOf ξ) P w) {c t : ℕ} (hc : c ≤ Rec.ht w)
    (hne : Rec.truncGe (Rec.ht w) (Rec.win c t P) ≠ Rec.emp) :
    ξ (Rec.merge (Rec.ht w) w (Rec.win c t P)) = true := by
  obtain ⟨i, hi⟩ := Rec.ne_emp_iff.1 hne
  simp only [Rec.truncGe_apply, Rec.win_apply] at hi
  have hi1 : Rec.ht w ≤ (i : ℕ) := by
    by_contra h
    rw [if_neg h] at hi
    exact hi rfl
  rw [if_pos hi1] at hi
  have hi2 : (i : ℕ) < t := by
    by_contra h
    rw [if_neg h] at hi
    exact hi rfl
  rw [if_pos hi2, if_pos (by omega)] at hi
  have e : Rec.merge (Rec.ht w) w (Rec.win c t P) = Rec.truncLt t (Rec.merge (Rec.ht w) w P) := by
    funext x
    simp only [Rec.merge_apply, Rec.win_apply, Rec.truncLt_apply]
    by_cases h1 : (x : ℕ) < Rec.ht w
    · have : (x : ℕ) < t := by omega
      simp [h1, this]
    · have : c ≤ (x : ℕ) := by omega
      simp [h1, this]
  obtain ⟨iw, hiw, hwne⟩ := Rec.exists_top hw
  have hpar : Rec.par (Rec.merge (Rec.ht w) w (Rec.win c t P)) ≠ Rec.emp := by
    apply Rec.par_ne_emp_of_two (i := iw) (j := i) (by omega)
    · simp only [Rec.merge_apply]
      rw [if_pos (by omega)]
      exact hwne
    · simp only [Rec.merge_apply, Rec.win_apply]
      rw [if_neg (by omega), if_pos hi2, if_pos (by omega)]
      exact hi
  rw [e] at hpar ⊢
  exact mem_treeOf.1 hQ.2 t hpar

/-- The bits attached to distinct pairs (column, good prefix) are distinct, so the total exponent
of `bitsOf cols U` dominates the double sum. -/
theorem sum_le_sum_bitsOf {A : ℕ} (cols U : Finset (Rec k m)) (G : Rec k m → Finset (Rec k m))
    (hcols : ∀ w ∈ cols, w ≠ Rec.emp)
    (hG : ∀ w ∈ cols, ∀ u' ∈ G w, Rec.par u' ≠ Rec.emp ∧
        (∀ i : Fin k, (i : ℕ) < Rec.ht w → u' i = none) ∧
        (∀ w₂ ∈ cols, ∀ i : Fin k, (i : ℕ) + 1 = Rec.ht w₂ → u' i = none) ∧
        ∃ u ∈ U, Rec.truncGe (Rec.ht w) u = u') :
    ∑ w ∈ cols, ∑ u' ∈ G w, lam A (Rec.gap u') ≤ ∑ v ∈ bitsOf cols U, lam A (Rec.gap v) := by
  classical
  rw [Finset.sum_sigma']
  set φ : (Σ _ : Rec k m, Rec k m) → Rec k m := fun x => Rec.merge (Rec.ht x.1) x.1 x.2 with hφ
  have hinj : ∀ x ∈ cols.sigma G, ∀ y ∈ cols.sigma G, φ x = φ y → x = y := by
    rintro ⟨w₁, u₁⟩ hx ⟨w₂, u₂⟩ hy hxy
    rw [mem_sigma] at hx hy
    obtain ⟨-, hs₁, ha₁, -⟩ := hG w₁ hx.1 u₁ hx.2
    obtain ⟨-, hs₂, ha₂, -⟩ := hG w₂ hy.1 u₂ hy.2
    obtain ⟨rfl, rfl⟩ := Rec.merge_inj (hcols w₁ hx.1) (hcols w₂ hy.1) hs₁ hs₂
      (ha₁ w₂ hy.1) (ha₂ w₁ hx.1) hxy
    rfl
  have hgap : ∀ x ∈ cols.sigma G, lam A (Rec.gap x.2) = lam A (Rec.gap (φ x)) := by
    rintro ⟨w, u'⟩ hx
    rw [mem_sigma] at hx
    obtain ⟨hp, hs, -, -⟩ := hG w hx.1 u' hx.2
    rw [hφ]
    dsimp only
    rw [Rec.gap_merge hp hs]
  rw [Finset.sum_congr rfl hgap, ← Finset.sum_image hinj (f := fun v => lam A (Rec.gap v))]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro v hv
    obtain ⟨⟨w, u'⟩, hx, rfl⟩ := mem_image.1 hv
    rw [mem_sigma] at hx
    obtain ⟨hp, -, -, u, hu, rfl⟩ := hG w hx.1 u' hx.2
    rw [mem_bitsOf]
    exact ⟨w, hx.1, u, hu, Rec.par_ne_emp_imp_ne_emp hp, (Rec.merge_truncGe _ _ _).symm⟩
  · intro v _ _
    exact lam_nonneg _ _

set_option maxHeartbeats 800000 in
/-- **Steps 1 and 2 of the proof of Proposition 4.2.**  Let `𝒜` be `A` columns and `ℛ` a set of at
most `N = kA` rows, all positive on `𝒜`.  If `ℛ` has more than `C² k²` distinct nonempty prefixes
at the highest cut, then a bad event occurs: choosing the cut `c*` maximizing `J(c)² E(c)` and the
lower cut `c_i` with half as many columns below, the columns between the two cuts force at least
`13 e` units of exponent among the bits that must all be one. -/
theorem core {A : ℕ} (hA1 : 1 ≤ A) (hAk : A ≤ k) (ξ : Rec k m → Bool)
    (𝒜 ℛ : Finset (Rec k m)) (h𝒜 : 𝒜.card = A) (hne : ∀ w ∈ 𝒜, w ≠ Rec.emp)
    (hℛ : ℛ.card ≤ k * A) (hpos : ∀ P ∈ ℛ, ∀ w ∈ 𝒜, Qent (treeOf ξ) P w)
    (hbig : 173056 * k ^ 2 < (prefSet ℛ (𝒜.sup Rec.ht)).card) :
    ∃ e, 173056 * k ^ 2 < e ∧ e ≤ 2 * k ^ 3 ∧ ξ ∈ BadSet A 13 e := by
  classical
  have hk1 : 1 ≤ k := hA1.trans hAk
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ, ∀ c, E c = (prefSet ℛ c).card := ⟨_, fun _ => rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ → ℕ, ∀ c, J c = (𝒜.filter fun w => Rec.ht w ≤ c).card :=
    ⟨_, fun _ => rfl⟩
  set hs := 𝒜.sup Rec.ht with hhs
  have hJs : J hs = A := by
    rw [hJ, filter_true_of_mem (fun w hw => Finset.le_sup (f := Rec.ht) hw), h𝒜]
  have hsk : hs ≤ k := Finset.sup_le fun w _ => Rec.ht_le_k w
  obtain ⟨cs, hcs, hmax⟩ := exists_max_image (range (k + 1)) (fun c => J c ^ 2 * E c)
    ⟨0, mem_range.2 (Nat.succ_pos k)⟩
  rw [mem_range] at hcs
  obtain ⟨j, hj⟩ : ∃ j, j = J cs := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = E cs := ⟨_, rfl⟩
  have h1 : A ^ 2 * E hs ≤ j ^ 2 * M := by
    have := hmax hs (mem_range.2 (by omega))
    rw [hJs] at this
    rw [hj, hM]
    exact this
  have hjA : j ≤ A := by
    rw [hj, hJ, ← h𝒜]
    exact card_filter_le _ _
  have hEs : 173056 * k ^ 2 + 1 ≤ E hs := by
    rw [hE]
    exact hbig
  have hApos : 0 < A ^ 2 := by positivity
  have hjM : 173056 * A ^ 2 * k ^ 2 < j ^ 2 * M := by
    have h2 : A ^ 2 * (173056 * k ^ 2 + 1) ≤ A ^ 2 * E hs := Nat.mul_le_mul_left _ hEs
    have h3 : A ^ 2 * (173056 * k ^ 2 + 1) = 173056 * A ^ 2 * k ^ 2 + A ^ 2 := by ring
    omega
  have hMK : 173056 * k ^ 2 < M := by
    have h2 : j ^ 2 * M ≤ A ^ 2 * M := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hjA 2)
    have h3 : A ^ 2 * E hs ≤ A ^ 2 * M := h1.trans h2
    have := Nat.le_of_mul_le_mul_left h3 hApos
    omega
  have hj1 : 1 ≤ j := by
    by_contra h0
    have : j = 0 := by omega
    rw [this] at hjM
    simp at hjM
  -- the lower cut
  have hex : ∃ c, j ≤ 2 * J c := ⟨cs, by omega⟩
  obtain ⟨ci, hci, hci_min⟩ : ∃ ci, j ≤ 2 * J ci ∧ ∀ c < ci, 2 * J c < j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun c hc => not_le.1 (Nat.find_min hex hc)⟩
  have hci_le : ci ≤ cs := by
    by_contra hlt
    have := hci_min cs (by omega)
    omega
  obtain ⟨cols, hcols_def⟩ : ∃ cols, cols = 𝒜.filter fun w => ci ≤ Rec.ht w ∧ Rec.ht w ≤ cs :=
    ⟨_, rfl⟩
  have hcolsA : cols ⊆ 𝒜 := by
    rw [hcols_def]
    exact filter_subset _ _
  have hcols_mem : ∀ w ∈ cols, w ∈ 𝒜 ∧ ci ≤ Rec.ht w ∧ Rec.ht w ≤ cs := by
    intro w hw
    rw [hcols_def, mem_filter] at hw
    exact hw
  have hcols : j < 2 * cols.card := by
    obtain ⟨low, hlow⟩ : ∃ low, low = 𝒜.filter fun w => Rec.ht w < ci := ⟨_, rfl⟩
    have hsub : (𝒜.filter fun w => Rec.ht w ≤ cs) ⊆ cols ∪ low := by
      intro w hw
      rw [mem_filter] at hw
      rw [mem_union, hcols_def, hlow, mem_filter, mem_filter]
      by_cases h : ci ≤ Rec.ht w
      · exact Or.inl ⟨hw.1, h, hw.2⟩
      · exact Or.inr ⟨hw.1, by omega⟩
    have hle : j ≤ cols.card + low.card := by
      rw [hj, hJ]
      exact (card_le_card hsub).trans (card_union_le _ _)
    have hlow2 : 2 * low.card < j := by
      rcases Nat.eq_zero_or_pos ci with h0 | hpos'
      · have : low = ∅ := by
          rw [hlow, h0]
          exact filter_false_of_mem fun w _ => Nat.not_lt_zero _
        rw [this]
        simp
        omega
      · have : low = 𝒜.filter fun w => Rec.ht w ≤ ci - 1 := by
          rw [hlow]
          exact filter_congr fun w _ => by omega
        rw [this, ← hJ]
        exact hci_min (ci - 1) (by omega)
    omega
  have hEci : E ci ≤ 4 * M := by
    have h2 := hmax ci (mem_range.2 (by omega))
    rw [← hj, ← hM] at h2
    have h3 : j ^ 2 ≤ 4 * J ci ^ 2 := by
      calc j ^ 2 ≤ (2 * J ci) ^ 2 := Nat.pow_le_pow_left hci 2
        _ = 4 * J ci ^ 2 := by ring
    have h4 : J ci ^ 2 * E ci ≤ J ci ^ 2 * (4 * M) := by
      calc J ci ^ 2 * E ci ≤ j ^ 2 * M := h2
        _ ≤ 4 * J ci ^ 2 * M := Nat.mul_le_mul_right _ h3
        _ = J ci ^ 2 * (4 * M) := by ring
    have h5 : 0 < J ci ^ 2 := by
      have : 1 ≤ J ci := by omega
      positivity
    exact Nat.le_of_mul_le_mul_left h4 h5
  obtain ⟨U, hU⟩ : ∃ U, U = prefSet ℛ ci := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = U.card := ⟨_, rfl⟩
  have heE : e = E ci := by rw [he, hU, hE]
  have he_ge : M ≤ e := by
    rw [heE, hM, hE, hE]
    exact card_prefSet_mono ℛ hci_le
  have he_le : e ≤ 4 * M := heE ▸ hEci
  have he_k : e ≤ 2 * k ^ 3 := by
    have h2 := card_prefSet_le ℛ ci
    have h3 : ℛ.card * (k + 1) ≤ k * A * (k + 1) := Nat.mul_le_mul_right _ hℛ
    have h4 : k * A * (k + 1) ≤ k * k * (2 * k) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hAk) (by omega)
    have h5 : k * k * (2 * k) = 2 * k ^ 3 := by ring
    rw [he, hU]
    omega
  refine ⟨e, by omega, he_k, cols, U, (card_le_card hcolsA).trans h𝒜.le, ?_, he.symm, ?_, ?_⟩
  · rw [hU]
    exact prefClosed_prefSet ℛ ci
  · -- the exponent of the required bits
    obtain ⟨N, hN⟩ : ∃ N, N = k * A := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = 4 * N * k / M := ⟨_, rfl⟩
    have hMpos : 0 < M := by omega
    have hq1 : 4 * N * k < M * (q + 1) := by
      rw [hq]
      exact Nat.lt_mul_div_succ _ hMpos
    have hq2 : q * M ≤ 4 * N * k := by
      rw [hq]
      exact Nat.div_mul_le_self _ _
    have hNk : N ≤ k * k := by
      rw [hN]
      exact Nat.mul_le_mul_left _ hAk
    have h4N : 4 * N ≤ M := by
      have : k * k = k ^ 2 := by ring
      omega
    obtain ⟨G, hG⟩ : ∃ G : Rec k m → Finset (Rec k m), ∀ w, G w =
        (prefSet ℛ (Rec.ht w)).filter fun u => Rec.par u ≠ Rec.emp ∧ Rec.gap u ≤ q :=
      ⟨_, fun _ => rfl⟩
    have hGcard : ∀ w ∈ cols, M ≤ 2 * (G w).card := by
      intro w hw
      rw [hG]
      refine card_good_ge ℛ (Rec.ht w) q N M (hN ▸ hℛ) h4N hq1 ?_
      rw [hM, hE]
      exact card_prefSet_mono ℛ (hcols_mem w hw).2.2
    have hGprop : ∀ w ∈ cols, ∀ u' ∈ G w, Rec.par u' ≠ Rec.emp ∧
        (∀ i : Fin k, (i : ℕ) < Rec.ht w → u' i = none) ∧
        (∀ w₂ ∈ cols, ∀ i : Fin k, (i : ℕ) + 1 = Rec.ht w₂ → u' i = none) ∧
        ∃ u ∈ U, Rec.truncGe (Rec.ht w) u = u' := by
      intro w hw u' hu'
      rw [hG, mem_filter] at hu'
      obtain ⟨hne', P, hP, t, ht, rfl⟩ := mem_prefSet.1 hu'.1
      have hciw := (hcols_mem w hw).2.1
      refine ⟨hu'.2.1, fun i hi => Rec.win_eq_none_of_lt hi,
        fun w₂ hw₂ i hi => Rec.win_eq_none_of_eq_none ((hpos P hP w₂ (hcolsA hw₂)).1 i hi),
        Rec.win ci t P, ?_, Rec.truncGe_win hciw t P⟩
      rw [hU]
      refine mem_prefSet.2 ⟨?_, P, hP, t, ht, rfl⟩
      intro he0
      apply hne'
      rw [← Rec.truncGe_win hciw t P, he0]
      funext i
      simp
    have hsum := sum_le_sum_bitsOf (A := A) cols U G (fun w hw => hne w (hcolsA hw)) hGprop
    refine le_trans ?_ hsum
    have hcols_pos : 0 < cols.card := by omega
    obtain ⟨w₀, hw₀⟩ := card_pos.1 hcols_pos
    have hG0 := hGcard w₀ hw₀
    obtain ⟨u₀, hu₀⟩ : (G w₀).Nonempty := card_pos.1 (by omega)
    rw [hG, mem_filter] at hu₀
    have hq_pos : 1 ≤ q := (Rec.gap_pos hu₀.2.1).trans hu₀.2.2
    have hqA : q ≤ A := by
      by_contra hlt
      push Not at hlt
      have h2 : (A + 1) * M ≤ q * M := Nat.mul_le_mul_right _ hlt
      have h3 : 4 * N * k = A * (4 * k ^ 2) := by rw [hN]; ring
      have h4 : A * (4 * k ^ 2) ≤ A * M := Nat.mul_le_mul_left _ (by omega)
      have h5 : (A + 1) * M = A * M + M := by ring
      omega
    have hAq : (0 : ℝ) < (A : ℝ) * q := by
      have h1' : (0 : ℝ) < A := by exact_mod_cast hA1
      have h2' : (0 : ℝ) < q := by exact_mod_cast hq_pos
      positivity
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.sqrt ((A : ℝ) * q) := ⟨_, rfl⟩
    have hxpos : 0 < x := by
      rw [hx]
      exact Real.sqrt_pos.2 hAq
    have hxsq : x ^ 2 = (A : ℝ) * q := by
      rw [hx]
      exact Real.sq_sqrt hAq.le
    have hterm : ∀ w ∈ cols, ∀ u' ∈ G w, 1 / x ≤ lam A (Rec.gap u') := by
      intro w hw u' hu'
      rw [hG, mem_filter] at hu'
      have hg1 := Rec.gap_pos hu'.2.1
      have hg1' : (1 : ℝ) ≤ (Rec.gap u' : ℝ) := by exact_mod_cast hg1
      have hgq : (Rec.gap u' : ℝ) ≤ q := by exact_mod_cast hu'.2.2
      have h1' : (0 : ℝ) < A := by exact_mod_cast hA1
      unfold lam
      rw [if_pos ⟨hg1, hu'.2.2.trans hqA⟩, hx]
      apply one_div_le_one_div_of_le
      · exact Real.sqrt_pos.2 (by positivity)
      · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hgq h1'.le)
    have hnat : 43264 * A * q < j ^ 2 := by
      have h2 : 43264 * A * q * M ≤ 173056 * A ^ 2 * k ^ 2 := by
        calc 43264 * A * q * M = 43264 * A * (q * M) := by ring
          _ ≤ 43264 * A * (4 * N * k) := Nat.mul_le_mul_left _ hq2
          _ = 173056 * A ^ 2 * k ^ 2 := by rw [hN]; ring
      have h3 : 43264 * A * q * M < j ^ 2 * M := lt_of_le_of_lt h2 hjM
      exact Nat.lt_of_mul_lt_mul_right h3
    have hjx : 208 * x < j := by
      by_contra hle
      push Not at hle
      have h2 : (j : ℝ) ^ 2 ≤ (208 * x) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg j) hle 2
      rw [mul_pow, hxsq] at h2
      have h3 : ((j ^ 2 : ℕ) : ℝ) ≤ ((43264 * A * q : ℕ) : ℝ) := by
        push_cast
        linarith
      have := Nat.cast_le.1 h3
      omega
    have hcx : 104 * x < cols.card := by
      have : (j : ℝ) < 2 * cols.card := by exact_mod_cast hcols
      linarith
    have heM : (e : ℝ) ≤ 4 * M := by exact_mod_cast he_le
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    calc (13 : ℝ) * e ≤ cols.card * ((M : ℝ) / 2 * (1 / x)) := by
          have e1 : (cols.card : ℝ) * ((M : ℝ) / 2 * (1 / x)) = cols.card * M / (2 * x) := by
            rw [div_mul_div_comm, mul_one, ← mul_div_assoc]
          rw [e1, le_div_iff₀ (by positivity)]
          calc (13 : ℝ) * e * (2 * x) = 26 * (e * x) := by ring
            _ ≤ 26 * (4 * M * x) := by
                have := mul_le_mul_of_nonneg_right heM hxpos.le
                linarith
            _ = 104 * x * M := by ring
            _ ≤ cols.card * M := mul_le_mul_of_nonneg_right hcx.le hM0
      _ = ∑ _w ∈ cols, ((M : ℝ) / 2 * (1 / x)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ cols, ∑ u' ∈ G w, lam A (Rec.gap u') := by
          refine sum_le_sum fun w hw => ?_
          have hc : (M : ℝ) ≤ 2 * (G w).card := by exact_mod_cast hGcard w hw
          have hx0 : 0 ≤ 1 / x := by positivity
          calc (M : ℝ) / 2 * (1 / x) ≤ (G w).card * (1 / x) :=
                mul_le_mul_of_nonneg_right (by linarith) hx0
            _ = (G w).card • (1 / x) := (nsmul_eq_mul _ _).symm
            _ ≤ _ := Finset.card_nsmul_le_sum _ _ _ (hterm w hw)
  · -- all the required bits are one
    intro v hv
    obtain ⟨w, hw, u, hu, hne', rfl⟩ := mem_bitsOf.1 hv
    rw [hU] at hu
    obtain ⟨-, P, hP, t, -, rfl⟩ := mem_prefSet.1 hu
    have hw' := hcols_mem w hw
    exact bit_true (hne w hw'.1) (hpos P hP w hw'.1) hw'.2.1 hne'

end NQT
