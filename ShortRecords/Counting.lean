import NearQuadraticTeaching.Record

open Finset NQT
open scoped Classical

noncomputable section

namespace ShortRecords

variable {α β γ ι : Type} {D E : Set α} {f : α → β} {g : α → γ} {n m : ℕ}

/-- An upper bound on the number of different values, with the input restricted to a set. -/
def Cover (D : Set α) (f : α → β) (n : ℕ) : Prop :=
  ∃ S : Finset β, #S ≤ n ∧ ∀ x ∈ D, f x ∈ S

namespace Cover

theorem mono (hf : Cover D f n) (he : E ⊆ D) (hn : n ≤ m) : Cover E f m := by
  obtain ⟨S,hs,h⟩ := hf
  exact ⟨S,hs.trans hn,fun x hx => h x (he hx)⟩

theorem weaken (hf : Cover D f n) (hn : n ≤ m) : Cover D f m := hf.mono Set.Subset.rfl hn

theorem of_card [Fintype β] (D : Set α) (f : α → β) : Cover D f (Fintype.card β) :=
  ⟨univ, le_rfl, fun _ _ => mem_univ _⟩

theorem of_image [Fintype α] (D : Set α) (f : α → β)
    (h : #(univ.image f) ≤ n) : Cover D f n :=
  ⟨_,h,fun x _ => mem_image_of_mem f (mem_univ x)⟩

theorem image_le (hf : Cover D f n) {S : Finset α} (hs : ∀ x ∈ S, x ∈ D) :
    #(S.image f) ≤ n := by
  obtain ⟨T,ht,h⟩ := hf
  refine (card_le_card ?_).trans ht
  exact image_subset_iff.mpr fun x hx => h x (hs x hx)

theorem card_le {S : Finset α} (hf : Cover D f n) (hs : ∀ x ∈ S, x ∈ D)
    (hi : Set.InjOn f D) : #S ≤ n := by
  rw [← card_image_of_injOn (f := f) (s := S) (hi.mono (show (↑S : Set α) ⊆ D from fun x => hs x))]
  exact hf.image_le hs

theorem singleton (h : ∀ x ∈ D, ∀ y ∈ D, f x = f y) : Cover D f 1 := by
  by_cases hd : D.Nonempty
  · obtain ⟨x,hx⟩ := hd
    exact ⟨{f x}, by simp, fun y hy => mem_singleton.mpr (h _ hy _ hx)⟩
  · exact ⟨∅, Nat.zero_le _, fun x hx => (hd ⟨x,hx⟩).elim⟩

theorem bind (hf : Cover D f n) (h : ∀ b, Cover {x | x ∈ D ∧ f x = b} g m) :
    Cover D g (n*m) := by
  obtain ⟨S,hs,hf⟩ := hf
  choose T ht hm using h
  refine ⟨S.biUnion T, card_biUnion_le.trans ?_, fun x hx => ?_⟩
  · exact (sum_le_sum (fun b (_ : b ∈ S) => ht b)).trans (by simpa using Nat.mul_le_mul_right m hs)
  · exact mem_biUnion.mpr ⟨_,hf x hx,hm _ x ⟨hx,rfl⟩⟩

theorem determines (hf : Cover D f n)
    (h : ∀ x ∈ D, ∀ y ∈ D, f x = f y → g x = g y) : Cover D g n := by
  rw [← Nat.mul_one n]
  exact hf.bind fun _ => singleton fun x hx y hy => h x hx.1 y hy.1 (hx.2.trans hy.2.symm)

theorem pair (hf : Cover D f n) (hg : Cover D g m) :
    Cover D (fun x => (f x,g x)) (n*m) := by
  refine hf.bind fun b => ?_
  have h := hg.mono (show {x | x ∈ D ∧ f x = b} ⊆ D from fun _ hx => hx.1) le_rfl
  exact h.determines fun _ hx _ hy he => Prod.ext (hx.2.trans hy.2.symm) he

theorem pi [Fintype ι] {β : ι → Type} {f : α → ∀ i, β i} {b : ι → ℕ}
    (h : ∀ i, Cover D (fun x => f x i) (b i)) : Cover D f (∏ i, b i) := by
  choose S hs hS using h
  refine ⟨Fintype.piFinset S, ?_, fun x hx => Fintype.mem_piFinset.mpr fun i => hS i x hx⟩
  rw [Fintype.card_piFinset]
  exact prod_le_prod' fun i _ => hs i

end Cover

theorem Cover.of_map [Fintype ι] {g : ι → β}
    (h : ∀ x ∈ D, ∃ z, g z = f x) : Cover D f (Fintype.card ι) :=
  ⟨univ.image g, card_image_le.trans (card_univ.le), fun x hx => by
    obtain ⟨z,hz⟩ := h x hx
    exact mem_image.mpr ⟨_,mem_univ _,hz⟩⟩

theorem Cover.small [Fintype β] {f : α → Finset β} (h : ∀ x ∈ D, #(f x) ≤ n) :
    Cover D f ((Fintype.card β + 1)^n) := by
  let decode (a : Fin n → Option β) := univ.filter fun y => ∃ j, a j = some y
  have hc : Fintype.card (Fin n → Option β) = (Fintype.card β + 1)^n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
  rw [← hc]
  apply Cover.of_map (g := decode)
  intro x hx
  let S := f x
  let e : S ↪ Fin n := S.equivFin.toEmbedding.trans (Fin.castLEEmb (h x hx))
  let a := fun i : Fin n => if H : ∃ z, e z = i then some H.choose.val else none
  refine ⟨a,?_⟩
  ext y
  simp only [decode, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i,hi⟩
    unfold a at hi
    split_ifs at hi with hi'
    · exact Option.some.inj hi ▸ hi'.choose.property
  · intro hy
    let z : S := ⟨y,hy⟩
    have H : ∃ z', e z' = e z := ⟨z,rfl⟩
    refine ⟨e z,?_⟩
    rw [show a (e z) = some H.choose.val from dif_pos H,e.injective H.choose_spec]

theorem log_cost (x v : ℕ) : v + 1 ≤ 2^(x + v / 2^x) := by
  rw [pow_add]
  have hpos : 0 < 2^x := by positivity
  have h := Nat.mul_le_mul_left (2^x) (Nat.lt_two_pow_self (n := v / 2^x))
  rw [Nat.mul_succ] at h
  have := Nat.mod_lt v hpos
  have := Nat.div_add_mod v (2^x)
  omega

theorem product_cost [Fintype ι] (v : ι → ℕ) (x a b : ℕ) :
    ∏ i, ((v i + 1)*2^a)^b ≤
      2^((Fintype.card ι * (x+a) + (∑ i, v i) / 2^x) * b) := by
  have h : (∑ i, v i / 2^x) ≤ (∑ i, v i) / 2^x := by
    rw [Nat.le_div_iff_mul_le (by positivity), sum_mul]
    exact sum_le_sum fun i _ => Nat.div_mul_le_self (v i) _
  calc
    _ ≤ ∏ i, (2^(x+a+v i / 2^x))^b := by
      apply prod_le_prod'
      intro i _
      rw [show x+a+v i / 2^x = (x+v i/2^x)+a by omega, pow_add]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (log_cost _ _)) _
    _ ≤ _ := by
      rw [prod_pow, prod_pow_eq_pow_sum, ← pow_mul, sum_add_distrib, sum_const,
        smul_eq_mul,card_univ]
      exact Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right b (Nat.add_le_add_left h _))

end ShortRecords
