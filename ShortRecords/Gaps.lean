import ShortRecords.Cut

open Finset NQT
open scoped Classical

noncomputable section

namespace ShortRecords

abbrev Probe (q m N : ℕ) := Fin N × Step q × Step q × Fin m

variable {q m N : ℕ} {S : Streams q m N}

def Hits (S : Streams q m N) (x : Probe q m N) : Prop :=
  Adj (S x.1) x.2.1 x.2.2.1 ∧ S x.1 x.2.2.1 = some x.2.2.2

def probeKey (S : Streams q m N) (x : Probe q m N) := key (S x.1) x.2.1

def gap (x : Probe q m N) := x.2.2.1.val - x.2.1.val

def interval (x : Probe q m N) : Finset (Fin N × Step q) := {x.1} ×ˢ Ico x.2.1 x.2.2.1

theorem hits_all (S : Streams q m N) :
    ∃ B : Finset (Probe q m N), #B = #(allPaid S) ∧ (∀ x ∈ B, Hits S x) ∧
      Set.InjOn (probeKey S) B := by
  let T := allPaid S
  have pick (x : T) : ∃ y, Hits S y ∧ probeKey S y = x.val := by
    obtain ⟨a,i,hi,he⟩ := mem_allPaid.mp x.property
    obtain ⟨j,hj⟩ := exists_adj hi
    obtain ⟨g,hg⟩ := Option.ne_none_iff_exists'.mp hj.2.1
    exact ⟨(a,i,j,g),⟨hj,hg⟩,he⟩
  choose f hf he using pick
  have hinj : Function.Injective f := by
    intro x y heq
    exact Subtype.ext ((he x).symm.trans ((congrArg (probeKey S) heq).trans (he y)))
  refine ⟨univ.image f,by rw [card_image_of_injective _ hinj,card_univ,Fintype.card_coe],?_,?_⟩
  · intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact hf x
  · intro y hy z hz h
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    exact congrArg f (Subtype.ext ((he x).symm.trans (h.trans (he u))))

theorem gap_sum {B : Finset (Probe q m N)} (hh : ∀ x ∈ B, Hits S x)
    (hi : Set.InjOn (probeKey S) B) : ∑ x ∈ B, gap x ≤ N * levels q := by
  have hd : (↑B : Set (Probe q m N)).PairwiseDisjoint interval := by
    rw [pairwiseDisjoint_iff]
    rintro ⟨a,i,j,g⟩ hx ⟨b,i',j',g'⟩ hy ⟨⟨u,t⟩,ht⟩
    simp only [mem_inter,interval,mem_product,mem_singleton,mem_Ico] at ht
    obtain ⟨⟨rfl,hti,htj⟩,⟨rfl,hti',htj'⟩⟩ := ht
    have ha : Adj (S u) i j := (hh _ hx).1
    have ha' : Adj (S u) i' j' := (hh _ hy).1
    rcases lt_trichotomy i i' with h|h|h
    · exact (ha'.1 (ha.2.2.2.2 _ h (hti'.trans_lt htj))).elim
    · exact hi hx hy (congrArg (key (S u)) h)
    · exact (ha.1 (ha'.2.2.2.2 _ h (hti.trans_lt htj'))).elim
  have hc := card_le_univ (B.biUnion interval)
  rw [card_biUnion hd] at hc
  simpa [interval,gap,card_product,Fin.card_Ico,Fintype.card_prod,Step] using hc

theorem short_probes [NeZero q] (S : Streams q m N) (t : ℕ)
    (ht : t = 1 ∨ N*q*t^2 ≤ #(allPaid S)) :
    ∃ B : Finset (Probe q m N), #B ≤ #(allPaid S) ∧ #(allPaid S) ≤ 2*#B ∧
      (∀ x ∈ B, Hits S x ∧ gap x*t^2 ≤ 2*q) ∧ Set.InjOn (probeKey S) B := by
  obtain ⟨V,hv,hh,hi⟩ := hits_all S
  let p := fun x : Probe q m N => gap x*t^2 ≤ 2*q
  let B := V.filter p
  refine ⟨B,(card_filter_le _ _).trans hv.le,?_,fun x hx =>
    ⟨hh x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩,
    hi.mono (show (↑B : Set (Probe q m N)) ⊆ V from fun _ hx => (mem_filter.mp hx).1)⟩
  rcases ht with rfl|ht
  · have hb : B = V := filter_eq_self.mpr fun x hx => by
      have hb := block_gap (hh _ hx).1.2.2.1
      simp only [p,gap,one_pow,mul_one]
      omega
    rw [hb,hv]
    omega
  · let U := V.filter fun x => ¬ p x
    have hu : #B + #U = #V := card_filter_add_card_filter_not _
    have hb : #U * 2 ≤ #(allPaid S) := by
      apply Nat.le_of_mul_le_mul_right _ (NeZero.pos q)
      calc
        _ = ∑ _x ∈ U, 2*q := by rw [sum_const,smul_eq_mul,Nat.mul_assoc]
        _ ≤ ∑ x ∈ U, gap x*t^2 := sum_le_sum fun x hx => le_of_not_ge (mem_filter.mp hx).2
        _ ≤ ∑ x ∈ V, gap x*t^2 := sum_le_sum_of_subset (filter_subset _ _)
        _ ≤ N * levels q * t^2 := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ (gap_sum hh hi)
        _ = N*q*t^2 * q := by unfold levels; ring
        _ ≤ _ := Nat.mul_le_mul_right _ ht
    omega

end ShortRecords
