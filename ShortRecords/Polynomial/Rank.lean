import ShortRecords.Polynomial.Features

noncomputable section

open Finset
open scoped Classical

namespace ShortRecords.Polynomial

open Module

variable {K : Type} [Field K] {k m L N u : ℕ}

structure Size (k m L N u : ℕ) : Prop where
  two : 2 ≤ k
  pos : 1 ≤ u
  length : L = u ^ 2
  short : L ≤ k
  bits : k ≤ 2 ^ u
  rows : N ≤ 2 ^ (3*u)
  alphabet : Fintype.card (Slot k m) ≤ k ^ 7

theorem Size.plot (s : Size k m L N u) :
    (L * Fintype.card (Slot k m) + 1)^(3*u) ≤ k^(27*u) := by
  have hk := s.two
  have h : L * Fintype.card (Slot k m) + 1 ≤ k^9 := by
    have hh := Nat.mul_le_mul s.short s.alphabet
    have h₈ : 1 ≤ k^8 := Nat.one_le_pow _ _ (by omega)
    rw [show k^9 = k^8 * k by ring]
    have he : k * k^7 = k^8 := by ring
    nlinarith
  exact (Nat.pow_le_pow_left h (3*u)).trans_eq (by rw [← pow_mul]; congr 1; omega)

abbrev Batch (k m L N : ℕ) := Fin N → History k m L

def Supported (M : Finset (Fin L)) (z : History k m L) :=
  ∀ j, j ∉ M → z j = none

variable (e : Encode (Slot k m) K)

def prior (D : Finset (Fin L)) (h : Batch k m L N) (i : Fin N) : Submodule K (Features K L) :=
  Submodule.span K (Set.range fun t : Iio i => phi e D (h t.val))

theorem prior_rank (D : Finset (Fin L)) (h : Batch k m L N) (i : Fin N) :
    finrank K (prior e D h i) ≤ N := by
  refine (finrank_range_le_card (R := K) (fun t : Iio i => phi e D (h t.val))).trans ?_
  rw [Fintype.card_coe]
  simp

theorem prior_eq {h h' : Batch k m L N} {i : Fin N} (he : ∀ t < i, h t = h' t)
    (D : Finset (Fin L)) : prior e D h i = prior e D h' i := by
  unfold prior
  congr 2
  funext t
  rw [he t.val (mem_Iio.mp t.property)]

def Fresh (D : Finset (Fin L)) (h : Batch k m L N) (i : Fin N) (z : History k m L) :=
  phi e D z ∉ prior e D h i

theorem fresh_mono {D E : Finset (Fin L)} (hd : D ⊆ E) {h : Batch k m L N} {i : Fin N}
    {z : History k m L} (hz : Fresh e D h i z) : Fresh e E h i z := by
  have he : prior e E h i ≤ (prior e D h i).comap (proj K D) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    change proj K D (phi e E (h t.val)) ∈ prior e D h i
    rw [proj_phi hd]
    exact Submodule.subset_span ⟨t,rfl⟩
  intro ha
  apply hz
  have hh := he ha
  rwa [Submodule.mem_comap,proj_phi hd] at hh

def charges (M : Finset (Fin L)) (h : Batch k m L N) (i : Fin N) (z : History k m L) :=
  M.filter fun j => Fresh e (Iio j) h i z

theorem charges_eq {h h' : Batch k m L N} {i : Fin N} (he : ∀ t < i, h t = h' t)
    (M : Finset (Fin L)) (z : History k m L) : charges e M h i z = charges e M h' i z := by
  ext j
  simp only [charges,mem_filter]
  simp only [Fresh,prior_eq e he]

theorem cut_code (M D : Finset (Fin L)) (A : Finset (History k m L))
    (hs : ∀ z ∈ A, Supported M z) :
    #A ≤ #(A.image (plot D)) * Fintype.card (Slot k m) ^ #(M \ D) := by
  let f (z : A) : ↥(A.image (plot D)) × (↥(M \ D) → Slot k m) :=
    (⟨plot D z.val,mem_image_of_mem _ z.property⟩,fun i => z.val i.val)
  have hi : Function.Injective f := by
    intro z w he
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ D
    · have hp : plot D z.val = plot D w.val := congrArg (fun x => x.1.val) he
      have hh := (mem_plot (z := z.val)).mpr ⟨hj,rfl⟩
      rw [hp] at hh
      exact (mem_plot.mp hh).2.symm
    by_cases hm : j ∈ M
    · exact congrFun (congrArg Prod.snd he) ⟨j,mem_sdiff.mpr ⟨hm,hj⟩⟩
    exact (hs _ z.property j hm).trans (hs _ w.property j hm).symm
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe] using Fintype.card_le_of_injective f hi

theorem supported_count (M : Finset (Fin L)) (A : Finset (History k m L))
    (hs : ∀ z ∈ A, Supported M z) :
    #A ≤ Fintype.card (Slot k m) ^ #M := by
  have hp : A.image (plot ∅) ⊆ {∅} := by
    rintro _ h
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    simp [plot]
  have h := (cut_code M ∅ A hs).trans (Nat.mul_le_mul_right _ (card_le_card hp))
  simpa using h

theorem low_rank_count [Fintype K] (s : Size k m L N u) (M D : Finset (Fin L))
    (A : Finset (History k m L)) (hs : ∀ z ∈ A, Supported M z)
    (h : Batch k m L N) (i : Fin N) (hp : ∀ z ∈ A, phi e D z ∈ prior e D h i)
    {t : ℕ} (ht : #(M \ D) ≤ t) :
    #A ≤ k^(27*u + 7*t) := by
  have hh := plot_card e A hp ((prior_rank e D h i).trans s.rows)
  rw [pow_add]
  refine (cut_code M D A hs).trans (Nat.mul_le_mul (hh.trans s.plot) ?_)
  rw [pow_mul]
  exact (Nat.pow_le_pow_left s.alphabet _).trans
    (Nat.pow_le_pow_right (by have := s.two; positivity) ht)

theorem tail_split (M : Finset (Fin L)) (ht : u ≤ #M) :
    ∃ D ⊆ M, #(M \ D) = u ∧ ∀ j ∈ M \ D, D ⊆ Iio j := by
  induction M using Finset.induction_on_min with
  | empty => exact ⟨∅,Subset.rfl,by symm; simpa using ht,by simp⟩
  | insert j M hj ih =>
    have hn : j ∉ M := fun h => (hj j h).false
    rw [card_insert_of_notMem hn] at ht
    by_cases hu : u ≤ #M
    · obtain ⟨D,hd,he,hb⟩ := ih hu
      have heq : insert j M \ insert j D = M \ D := by ext i; simp; grind
      refine ⟨insert j D,insert_subset_insert j hd,by rwa [heq],?_⟩
      rw [heq]
      intro i hi
      exact insert_subset_iff.mpr ⟨mem_Iio.mpr (hj i (mem_sdiff.mp hi).1),hb i hi⟩
    refine ⟨∅,empty_subset _,?_,fun _ _ => empty_subset _⟩
    rw [sdiff_empty,card_insert_of_notMem hn]
    omega

end ShortRecords.Polynomial

end
