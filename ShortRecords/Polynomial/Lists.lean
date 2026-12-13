import ShortRecords.Polynomial.Rank

noncomputable section

open Finset
open scoped Classical

namespace ShortRecords.Polynomial

variable {K : Type} [Field K] [Fintype K] {k m L N u : ℕ}

theorem Size.short_count (s : Size k m L N u) (M : Finset (Fin L))
    (A : Finset (History k m L)) (hs : ∀ z ∈ A, Supported M z)
    {t : ℕ} (ht : #M ≤ t) : #A ≤ k^(7*t) := by
  rw [pow_mul]
  have hk : 0 < k := by have := s.two; omega
  exact (supported_count M A hs).trans ((Nat.pow_le_pow_left s.alphabet _).trans
    (Nat.pow_le_pow_right (by positivity) ht))

theorem Size.threshold (s : Size k m L N u) : k^(34*u) ≤ 2^(34*L) := by
  refine (Nat.pow_le_pow_left s.bits _).trans_eq ?_
  rw [← pow_mul,s.length]
  congr 1
  ring

variable (e : Encode (Slot k m) K)

/-- If the survivors exceed the permitted list, we can choose N of them,
each independent of the earlier histories through the last u checks. -/
theorem extract (s : Size k m L N u) (M : Finset (Fin L))
    (A : Finset (History k m L)) (hs : ∀ z ∈ A, Supported M z)
    (ha : 2^(34*L) < #A) :
    ∃ h : Batch k m L N, ∀ i, h i ∈ A ∧ u ≤ #(charges e M h i (h i)) := by
  have hk : 0 < k := by have := s.two; omega
  have hM : u ≤ #M := by
    by_contra! h
    exact ha.not_ge ((s.short_count M A hs h.le).trans
      ((Nat.pow_le_pow_right hk (by omega : 7*u ≤ 34*u)).trans s.threshold))
  obtain ⟨D,_,hd,hcut⟩ := tail_split M hM
  have can (h : Batch k m L N) (i : Fin N) : ∃ z ∈ A, Fresh e D h i z := by
    by_contra! hn
    have hp : ∀ z ∈ A, phi e D z ∈ prior e D h i := fun z hz => by_contra (hn z hz)
    have hh := low_rank_count e s M D A hs h i hp hd.le
    rw [show 27*u+7*u = 34*u by omega] at hh
    exact ha.not_ge (hh.trans s.threshold)
  have pick (t : ℕ) : ∃ h : Batch k m L N, ∀ i : Fin N, i.val < t →
      h i ∈ A ∧ Fresh e D h i (h i) := by
    induction t with
    | zero => exact ⟨fun _ _ => none,fun i hi => by omega⟩
    | succ t ih =>
      obtain ⟨h,hh⟩ := ih
      by_cases ht : t < N
      · let j : Fin N := ⟨t,ht⟩
        have hjv : j.val = t := rfl
        obtain ⟨z,hz,hf⟩ := can h j
        refine ⟨Function.update h j z,fun i hi => ?_⟩
        have hprev : ∀ b < i, Function.update h j z b = h b :=
          fun b hb => Function.update_of_ne (show b ≠ j from by omega) z h
        unfold Fresh
        rw [prior_eq e hprev]
        by_cases hij : i = j
        · subst i
          rw [Function.update_self]
          exact ⟨hz,hf⟩
        rw [Function.update_of_ne hij]
        exact hh i (by omega)
      exact ⟨h,fun i _ => hh i (by omega)⟩
  obtain ⟨h,hh⟩ := pick N
  refine ⟨h,fun i => ⟨(hh i i.isLt).1,?_⟩⟩
  rw [← hd]
  exact card_le_card fun j hj => mem_filter.mpr
    ⟨(mem_sdiff.mp hj).1,fresh_mono e (hcut j hj) (hh i i.isLt).2⟩

def choices (M : Finset (Fin L)) (h : Batch k m L N) (i : Fin N) (d : ℕ) :=
  univ.filter fun z => Supported M z ∧ #(charges e M h i z) = d

omit [Fintype K] in
theorem choices_eq (M : Finset (Fin L)) {h h' : Batch k m L N} {i : Fin N}
    (he : ∀ t < i, h t = h' t) (d : ℕ) :
    choices e M h i d = choices e M h' i d := by
  simp only [choices,charges_eq e he]

theorem choices_count (s : Size k m L N u) (M : Finset (Fin L))
    (h : Batch k m L N) (i : Fin N) (d : ℕ) (hd : u ≤ d) :
    #(choices e M h i d) ≤ k^(48*d) := by
  let A := choices e M h i d
  have hs : ∀ z ∈ A, Supported M z := fun _ hz => (mem_filter.mp hz).2.1
  have hk : 0 < k := by have := s.two; omega
  have hu := s.pos
  by_cases hm : #M ≤ d+1
  · exact (s.short_count M A hs hm).trans (Nat.pow_le_pow_right hk (by omega))
  let C (j : Fin L) := A.filter fun z =>
    #(M \ Iio j) ≤ d+1 ∧ phi e (Iio j) z ∈ prior e (Iio j) h i
  have hcover : A ⊆ M.biUnion C := by
    intro z hz
    let B := charges e M h i z
    have hb : #B = d := (mem_filter.mp hz).2.2
    have hn : (M \ B).Nonempty := by
      by_contra h'
      have hsub : M ⊆ B := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h')
      have := card_le_card hsub
      omega
    let j := (M \ B).max' hn
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp (max'_mem (M \ B) hn)
    have he : phi e (Iio j) z ∈ prior e (Iio j) h i :=
      by_contra fun he' => hj' (mem_filter.mpr ⟨hj,he'⟩)
    have hsub : M \ Iio j ⊆ insert j B := by
      intro b hmem
      obtain ⟨hmb,hbj⟩ := mem_sdiff.mp hmem
      by_cases h : b ∈ B
      · exact mem_insert_of_mem h
      exact mem_insert.mpr (.inl (le_antisymm (le_max' _ _ (mem_sdiff.mpr ⟨hmb,h⟩))
        (le_of_not_gt (fun h => hbj (mem_Iio.mpr h)))))
    have hc := (card_le_card hsub).trans (card_insert_le _ _)
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hz,by omega,he⟩⟩
  have hb (j : Fin L) (_ : j ∈ M) : #(C j) ≤ k^(27*u + 7*(d+1)) := by
    rcases (C j).eq_empty_or_nonempty with h' | ⟨z,hz⟩
    · simp [h']
    exact low_rank_count e s M (Iio j) (C j)
      (fun z hz => hs z (mem_filter.mp hz).1) h i
      (fun _ hz => (mem_filter.mp hz).2.2) (mem_filter.mp hz).2.1
  have hsum := ((card_le_card hcover).trans card_biUnion_le).trans (sum_le_sum hb)
  rw [sum_const,smul_eq_mul] at hsum
  have hmk : #M ≤ k := (by simpa using card_le_univ M : #M ≤ L).trans s.short
  refine hsum.trans ((Nat.mul_le_mul_right _ hmk).trans ?_)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right hk (by omega)

def code {X : Type} (A : Finset X) (x : X) :=
  if h : x ∈ A then ((Fintype.equivFin A) ⟨x,h⟩).val else 0

theorem code_lt {X : Type} {A : Finset X} {x : X} (hx : x ∈ A) : code A x < #A := by
  rw [code,dif_pos hx]
  simpa using ((Fintype.equivFin A) ⟨x,hx⟩).isLt

theorem code_inj {X : Type} {A : Finset X} {x y : X} (hx : x ∈ A) (hy : y ∈ A)
    (h : code A x = code A y) : x = y := by
  rw [code,code,dif_pos hx,dif_pos hy] at h
  exact congrArg Subtype.val ((Fintype.equivFin A).injective (Fin.ext h))

def packets (M : Finset (Fin L)) (d : Fin N → Fin (L+1)) :=
  univ.filter fun h : Batch k m L N => ∀ i, h i ∈ choices e M h i (d i).val

theorem packet_count (s : Size k m L N u) (M : Finset (Fin L))
    (d : Fin N → Fin (L+1)) (hd : ∀ i, u ≤ (d i).val) :
    #(packets e M d) ≤ k^(48 * ∑ i, (d i).val) := by
  let A := packets e M d
  have ha (h : A) (i : Fin N) : h.val i ∈ choices e M h.val i (d i).val :=
    (mem_filter.mp h.property).2 i
  let f (h : A) (i : Fin N) : Fin (k^(48*(d i).val)) :=
    ⟨code (choices e M h.val i (d i).val) (h.val i),
      (code_lt (ha h i)).trans_le (choices_count e s M _ i _ (hd i))⟩
  have hi : Function.Injective f := by
    intro h h' he
    apply Subtype.ext
    funext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hh : code (choices e M h.val i (d i).val) (h.val i) =
          code (choices e M h'.val i (d i).val) (h'.val i) :=
        congrArg Fin.val (congrFun he i)
      have hh' := ha h i
      rw [choices_eq e M ih] at hh hh'
      exact code_inj hh' (ha h' i) hh
  have hh := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_pi] at hh
  simp only [Fintype.card_fin,prod_pow_eq_pow_sum,← Finset.mul_sum] at hh
  exact hh

end ShortRecords.Polynomial

end
