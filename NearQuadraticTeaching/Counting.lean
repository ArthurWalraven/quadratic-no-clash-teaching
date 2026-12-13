import NearQuadraticTeaching.Record

/-!
# Counting prefix-closed sets and lists with few prefixes (bound (4.3))
-/

open Finset

namespace NQT

variable {k m : ℕ}

/-- A set of nonempty records that is closed under taking nonempty prefixes. -/
def PrefClosed (U : Finset (Rec k m)) : Prop :=
  Rec.emp ∉ U ∧ ∀ u ∈ U, ∀ t : ℕ, Rec.truncLt t u = Rec.emp ∨ Rec.truncLt t u ∈ U

/-- A nonempty record is obtained from its parent by appending its top letter. -/
theorem Rec.exists_snoc_par {w : Rec k m} (h : w ≠ Rec.emp) :
    ∃ (i : Fin k) (g : Fin m), w = Rec.snoc (Rec.par w) i g := by
  obtain ⟨i, hi, hne⟩ := Rec.exists_top h
  obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.1 hne
  refine ⟨i, g, ?_⟩
  funext j
  simp only [Rec.snoc_apply, Rec.par, Rec.truncLt_apply]
  by_cases h1 : (j : ℕ) = (i : ℕ)
  · rw [if_pos h1]
    have : j = i := Fin.ext h1
    rw [this, hg]
  · rw [if_neg h1]
    by_cases h2 : (j : ℕ) < Rec.ht w - 1
    · rw [if_pos h2]
    · rw [if_neg h2]
      exact Rec.eq_none_of_ht_le le_rfl (by omega)

/-- A truncation of the same height as the record is the record itself. -/
theorem Rec.truncLt_eq_self_of_ht_le {w : Rec k m} {t : ℕ}
    (h : Rec.ht w ≤ Rec.ht (Rec.truncLt t w)) : Rec.truncLt t w = w :=
  Rec.truncLt_of_ht_le (h.trans (Rec.ht_truncLt_le t w))

/-- Removing a record of maximal height from a prefix-closed set leaves a prefix-closed set. -/
theorem PrefClosed.erase_max {U : Finset (Rec k m)} (hU : PrefClosed U) {u : Rec k m}
    (hmax : ∀ u' ∈ U, Rec.ht u' ≤ Rec.ht u) : PrefClosed (U.erase u) := by
  refine ⟨fun h => hU.1 (mem_of_mem_erase h), ?_⟩
  intro u' hu' t
  have hu'U := mem_of_mem_erase hu'
  rcases hU.2 u' hu'U t with h | h
  · exact Or.inl h
  · right
    rw [mem_erase]
    refine ⟨?_, h⟩
    intro heq
    have h1 : Rec.ht u' ≤ Rec.ht (Rec.truncLt t u') := by
      rw [heq]
      exact hmax u' hu'U
    exact (ne_of_mem_erase hu') ((Rec.truncLt_eq_self_of_ht_le h1).symm.trans heq)

open Classical in
/-- Every prefix-closed set of `e + 1` records is obtained from a prefix-closed set of `e`
records by adding a child of one of its elements (or of the empty record). -/
theorem prefClosed_succ_subset (e : ℕ) :
    (univ.filter fun U : Finset (Rec k m) => PrefClosed U ∧ U.card = e + 1) ⊆
      (univ.filter fun U : Finset (Rec k m) => PrefClosed U ∧ U.card = e).biUnion
        (fun U' => ((insert Rec.emp U') ×ˢ (univ : Finset (Fin k × Fin m))).image
          (fun q => insert (Rec.snoc q.1 q.2.1 q.2.2) U')) := by
  intro U hU
  rw [mem_filter] at hU
  obtain ⟨-, hPC, hcard⟩ := hU
  have hne : U.Nonempty := by
    rw [← card_pos]; omega
  obtain ⟨u, huU, hmax⟩ := exists_max_image U Rec.ht hne
  have hu_ne : u ≠ Rec.emp := fun h => hPC.1 (h ▸ huU)
  rw [mem_biUnion]
  refine ⟨U.erase u, ?_, ?_⟩
  · rw [mem_filter]
    refine ⟨mem_univ _, hPC.erase_max hmax, ?_⟩
    rw [card_erase_of_mem huU]; omega
  · obtain ⟨i, g, hig⟩ := Rec.exists_snoc_par hu_ne
    rw [mem_image]
    refine ⟨(Rec.par u, i, g), ?_, ?_⟩
    · rw [mem_product]
      refine ⟨?_, mem_univ _⟩
      rw [mem_insert]
      rcases hPC.2 u huU (Rec.ht u - 1) with h | h
      · exact Or.inl h
      · right
        rw [mem_erase]
        refine ⟨?_, h⟩
        intro heq
        have heq' : Rec.par u = u := heq
        have hlt := Rec.ht_par_lt hu_ne
        rw [heq'] at hlt
        exact lt_irrefl _ hlt
    · show insert (Rec.snoc (Rec.par u) i g) (U.erase u) = U
      rw [← hig, insert_erase huU]

open Classical in
/-- There are at most `((e + 1) k m) ^ e` prefix-closed sets of `e` nonempty records: store the
prefixes in a rooted tree and give, for each vertex, its parent and its last letter. -/
theorem card_prefClosed_le (e : ℕ) :
    (univ.filter fun U : Finset (Rec k m) => PrefClosed U ∧ U.card = e).card ≤
      ((e + 1) * (k * m)) ^ e := by
  induction e with
  | zero =>
    rw [pow_zero]
    have hsub : (univ.filter fun U : Finset (Rec k m) => PrefClosed U ∧ U.card = 0) ⊆ {∅} := by
      intro U hU
      rw [mem_filter] at hU
      rw [mem_singleton]
      exact card_eq_zero.1 hU.2.2
    exact (card_le_card hsub).trans (card_singleton _).le
  | succ e ih =>
    calc (univ.filter fun U : Finset (Rec k m) => PrefClosed U ∧ U.card = e + 1).card
        ≤ ((univ.filter fun U : Finset (Rec k m) => PrefClosed U ∧ U.card = e).biUnion
            (fun U' => ((insert Rec.emp U') ×ˢ (univ : Finset (Fin k × Fin m))).image
              (fun q => insert (Rec.snoc q.1 q.2.1 q.2.2) U'))).card :=
          card_le_card (prefClosed_succ_subset e)
      _ ≤ ∑ U' ∈ univ.filter fun U : Finset (Rec k m) => PrefClosed U ∧ U.card = e,
            (((insert Rec.emp U') ×ˢ (univ : Finset (Fin k × Fin m))).image
              (fun q => insert (Rec.snoc q.1 q.2.1 q.2.2) U')).card := card_biUnion_le
      _ ≤ ∑ _U' ∈ univ.filter fun U : Finset (Rec k m) => PrefClosed U ∧ U.card = e,
            (e + 1) * (k * m) := by
          refine sum_le_sum fun U' hU' => ?_
          rw [mem_filter] at hU'
          refine card_image_le.trans ?_
          rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          refine Nat.mul_le_mul_right _ ?_
          have := card_insert_le Rec.emp U'
          omega
      _ = (univ.filter fun U : Finset (Rec k m) => PrefClosed U ∧ U.card = e).card *
            ((e + 1) * (k * m)) := by rw [sum_const, smul_eq_mul]
      _ ≤ ((e + 1) * (k * m)) ^ e * ((e + 1) * (k * m)) := Nat.mul_le_mul_right _ ih
      _ = ((e + 1) * (k * m)) ^ (e + 1) := (pow_succ _ _).symm
      _ ≤ ((e + 1 + 1) * (k * m)) ^ (e + 1) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _

/-- The set of nonempty prefixes of the words of a list. -/
def pfx {N : ℕ} (s : Fin N → Rec k m) : Finset (Rec k m) :=
  ((univ ×ˢ range (k + 1)).image fun p : Fin N × ℕ => Rec.truncLt p.2 (s p.1)).erase Rec.emp

theorem prefClosed_pfx {N : ℕ} (s : Fin N → Rec k m) : PrefClosed (pfx s) := by
  refine ⟨by simp [pfx], ?_⟩
  intro u hu t
  by_cases h : Rec.truncLt t u = Rec.emp
  · exact Or.inl h
  · right
    unfold pfx at hu ⊢
    rw [mem_erase] at hu ⊢
    refine ⟨h, ?_⟩
    obtain ⟨-, hu⟩ := hu
    rw [mem_image] at hu ⊢
    obtain ⟨⟨a, t'⟩, hp, rfl⟩ := hu
    rw [mem_product, mem_range] at hp
    refine ⟨(a, min t t'), ?_, ?_⟩
    · simp only [mem_product, mem_univ, mem_range, true_and]
      have := hp.2
      omega
    · exact (Rec.truncLt_truncLt t t' (s a)).symm

/-- Every word of a list is empty or one of its own nonempty prefixes. -/
theorem mem_insert_emp_pfx {N : ℕ} (s : Fin N → Rec k m) (a : Fin N) :
    s a ∈ insert Rec.emp (pfx s) := by
  rw [mem_insert]
  by_cases h : s a = Rec.emp
  · exact Or.inl h
  · right
    unfold pfx
    rw [mem_erase]
    refine ⟨h, ?_⟩
    rw [mem_image]
    refine ⟨(a, k), ?_, Rec.truncLt_of_ht_le (Rec.ht_le_k _)⟩
    simp

open Classical in
/-- **Bound (4.3)**: the number of lists of `N` words with at most `K` distinct nonempty
prefixes. -/
theorem card_lists_le (hk : 1 ≤ k) (hm : 1 ≤ m) (N K : ℕ) :
    (univ.filter fun s : Fin N → Rec k m => (pfx s).card ≤ K).card ≤
      (K + 1) * ((K + 1) * (k * m)) ^ K * (K + 1) ^ N := by
  have hsub : (univ.filter fun s : Fin N → Rec k m => (pfx s).card ≤ K) ⊆
      (range (K + 1)).biUnion (fun e =>
        (univ.filter fun U : Finset (Rec k m) => PrefClosed U ∧ U.card = e).biUnion
          (fun U => Fintype.piFinset (fun _ : Fin N => insert Rec.emp U))) := by
    intro s hs
    rw [mem_filter] at hs
    rw [mem_biUnion]
    refine ⟨(pfx s).card, mem_range.2 (by have := hs.2; omega), ?_⟩
    rw [mem_biUnion]
    refine ⟨pfx s, ?_, ?_⟩
    · rw [mem_filter]
      exact ⟨mem_univ _, prefClosed_pfx s, rfl⟩
    · rw [Fintype.mem_piFinset]
      exact mem_insert_emp_pfx s
  have hkm : 1 ≤ k * m := Nat.mul_pos hk hm
  calc (univ.filter fun s : Fin N → Rec k m => (pfx s).card ≤ K).card
      ≤ ((range (K + 1)).biUnion (fun e =>
        (univ.filter fun U : Finset (Rec k m) => PrefClosed U ∧ U.card = e).biUnion
          (fun U => Fintype.piFinset (fun _ : Fin N => insert Rec.emp U)))).card :=
        card_le_card hsub
    _ ≤ ∑ e ∈ range (K + 1),
        ((univ.filter fun U : Finset (Rec k m) => PrefClosed U ∧ U.card = e).biUnion
          (fun U => Fintype.piFinset (fun _ : Fin N => insert Rec.emp U))).card :=
        card_biUnion_le
    _ ≤ ∑ _e ∈ range (K + 1), ((K + 1) * (k * m)) ^ K * (K + 1) ^ N := by
        refine sum_le_sum fun e he => ?_
        rw [mem_range] at he
        calc ((univ.filter fun U : Finset (Rec k m) => PrefClosed U ∧ U.card = e).biUnion
              (fun U => Fintype.piFinset (fun _ : Fin N => insert Rec.emp U))).card
            ≤ ∑ U ∈ univ.filter fun U : Finset (Rec k m) => PrefClosed U ∧ U.card = e,
                (Fintype.piFinset (fun _ : Fin N => insert Rec.emp U)).card := card_biUnion_le
          _ ≤ ∑ _U ∈ univ.filter fun U : Finset (Rec k m) => PrefClosed U ∧ U.card = e,
                (K + 1) ^ N := by
              refine sum_le_sum fun U hU => ?_
              rw [mem_filter] at hU
              rw [Fintype.card_piFinset_const]
              refine Nat.pow_le_pow_left ?_ _
              have := card_insert_le Rec.emp U
              omega
          _ = (univ.filter fun U : Finset (Rec k m) => PrefClosed U ∧ U.card = e).card *
                (K + 1) ^ N := by rw [sum_const, smul_eq_mul]
          _ ≤ ((e + 1) * (k * m)) ^ e * (K + 1) ^ N :=
              Nat.mul_le_mul_right _ (card_prefClosed_le e)
          _ ≤ ((K + 1) * (k * m)) ^ K * (K + 1) ^ N := by
              refine Nat.mul_le_mul_right _ ?_
              calc ((e + 1) * (k * m)) ^ e ≤ ((K + 1) * (k * m)) ^ e :=
                    Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
                _ ≤ ((K + 1) * (k * m)) ^ K :=
                    Nat.pow_le_pow_right (Nat.mul_pos (by omega) hkm) (by omega)
    _ = (K + 1) * ((K + 1) * (k * m)) ^ K * (K + 1) ^ N := by
        rw [sum_const, card_range, smul_eq_mul, mul_assoc]

end NQT
