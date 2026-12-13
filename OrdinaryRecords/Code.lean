import OrdinaryRecords.Packet

open Finset Filter
open scoped Classical

noncomputable section

namespace ShortRecords.Sample

variable {I α β γ : Type} {n m : ℕ}

abbrev Domain (I α : Type) := I → Finset α → Prop
abbrev Output (I α β : Type) := I → Finset α → β → Prop

/-- On each admitted sample the encoder can use at most n sample locations
and n bits to report a value satisfying the required relation. -/
def Code (D : Domain I α) (R : Output I α β) (n : ℕ) :=
  ∃ M : Finset α → Finset β, (∀ U, #(M U) ≤ 2^n) ∧
    ∀ x S, D x S → ∃ U ⊆ S, #U ≤ n ∧ ∃ y ∈ M U, R x S y

def Refine (D : Domain I α) (R : Output I α β) (y : β) : Domain I α :=
  fun x S => D x S ∧ R x S y

def Predict (f : I → α → β) : Output I α (α → β) :=
  fun x S y => ∀ i ∈ S, y i = f x i

def join (n m : ℕ) := 3*(n+m)

variable {D E : Domain I α} {R : Output I α β} {T : Output I α γ}

namespace Code

theorem mono (h : Code D R n) (he : ∀ x S, E x S → D x S) (hn : n ≤ m) : Code E R m := by
  obtain ⟨M,hm,h⟩ := h
  refine ⟨M,fun U => (hm U).trans (Nat.pow_le_pow_right (by decide) hn),?_⟩
  intro x S hx
  obtain ⟨U,hu,hc,hy⟩ := h x S (he x S hx)
  exact ⟨U,hu,hc.trans hn,hy⟩

theorem weaken (h : Code D R n) (hn : n ≤ m) : Code D R m :=
  h.mono (fun _ _ h => h) hn

theorem map (h : Code D R n) (g : β → γ)
    (hg : ∀ x S, D x S → ∀ y, R x S y → T x S (g y)) : Code D T n := by
  obtain ⟨M,hm,h⟩ := h
  refine ⟨fun U => (M U).image g,fun U => card_image_le.trans (hm U),?_⟩
  intro x S hx
  obtain ⟨U,hu,hc,y,hy,hr⟩ := h x S hx
  exact ⟨U,hu,hc,g y,mem_image_of_mem _ hy,hg x S hx _ hr⟩

theorem relax {T : Output I α β} (h : Code D R n)
    (hg : ∀ x S, D x S → ∀ y, R x S y → T x S y) : Code D T n :=
  h.map id hg

theorem union_bound (S : Finset α) (f : α → Finset β) (h : ∀ i ∈ S, #(f i) ≤ n) :
    #(S.biUnion f) ≤ #S*n := by
  refine card_biUnion_le.trans ?_
  simpa only [smul_eq_mul] using sum_le_card_nsmul S _ n h

theorem bind (h : Code D R n) (k : ∀ y, Code (Refine D R y) T m) :
    Code D T (join n m) := by
  obtain ⟨M,hm,h⟩ := h
  choose L hl hk using k
  let G (U V : Finset α) := (M U).biUnion fun y => L y V
  have hc (U V) : #(G U V) ≤ 2^(n+m) := by
    rw [pow_add]
    exact (union_bound _ _ (fun y _ => hl y V)).trans (Nat.mul_le_mul_right _ (hm U))
  let H (W U : Finset α) := W.powerset.biUnion fun V => G U V
  let J (W : Finset α) := W.powerset.biUnion fun U => H W U
  refine ⟨fun W => if #W ≤ n+m then J W else ∅,?_,?_⟩
  · intro W
    dsimp only
    split_ifs with hw
    · have hH (U) : #(H W U) ≤ #W.powerset*2^(n+m) := union_bound _ _ (fun V _ => hc U V)
      have hh : #(J W) ≤ #W.powerset*(#W.powerset*2^(n+m)) :=
        union_bound _ _ (fun U _ => hH U)
      rw [card_powerset,← pow_add,← pow_add] at hh
      exact hh.trans (Nat.pow_le_pow_right (by decide) (by unfold join;omega))
    · simp
  intro x S hx
  obtain ⟨U,hu,hU,y,hy,hr⟩ := h x S hx
  obtain ⟨V,hv,hV,z,hz,ht⟩ := hk y x S ⟨hx,hr⟩
  have hw := (card_union_le U V).trans (Nat.add_le_add hU hV)
  refine ⟨U ∪ V,union_subset hu hv,by unfold join;omega,z,?_,ht⟩
  simp only [if_pos hw]
  exact mem_biUnion.mpr ⟨U,mem_powerset.mpr subset_union_left,
    mem_biUnion.mpr ⟨V,mem_powerset.mpr subset_union_right,mem_biUnion.mpr ⟨y,hy,hz⟩⟩⟩

theorem pair (h : Code D R n) (k : Code D T m) :
    Code D (fun x S y => R x S y.1 ∧ T x S y.2 : Output I α (β × γ)) (join n m) := by
  apply h.bind
  intro y
  exact (k.mono (fun _ _ h => h.1) le_rfl).map (fun z => (y,z))
    (fun _ _ h _ ht => ⟨h.2,ht⟩)

theorem one (y : β) (h : ∀ x S, D x S → R x S y) : Code D R n := by
  refine ⟨fun _ => {y},fun _ => ?_,fun x S hx => ⟨∅,empty_subset _,by simp,
    y,mem_singleton_self _,h x S hx⟩⟩
  rw [card_singleton]
  exact Nat.one_le_two_pow

theorem finite (B : Finset β) (hb : #B ≤ 2^n) (h : ∀ x S, D x S → ∃ y ∈ B, R x S y) :
    Code D R n :=
  ⟨fun _ => B,fun _ => hb,fun x S hx => ⟨∅,empty_subset _,by simp,h x S hx⟩⟩

theorem subset {R : Output I α (Finset α)}
    (h : ∀ x S, D x S → ∃ U ⊆ S, #U ≤ n ∧ R x S U) : Code D R n := by
  refine ⟨fun U => {U},fun _ => by rw [card_singleton];exact Nat.one_le_two_pow,?_⟩
  intro x S hx
  obtain ⟨U,hu,hc,hr⟩ := h _ _ hx
  exact ⟨U,hu,hc,U,mem_singleton_self _,hr⟩

/-- A message determines predictions on all sites that can occur with it
when any two compatible samples agree on their intersection. -/
theorem predict [Nonempty γ] (h : Code D R n) (f : I → α → γ)
    (he : ∀ y x S z U i, D x S → R x S y → D z U → R z U y → i ∈ S → i ∈ U →
      f x i = f z i) : Code D (Predict f) n := by
  let fits (y : β) (i : α) (x : I) := ∃ S, D x S ∧ R x S y ∧ i ∈ S
  let value := fun y i => if H : ∃ x, fits y i x then f H.choose i else Classical.arbitrary γ
  apply h.map value
  intro x S hx y hy i hi
  have H : ∃ z, fits y i z := ⟨x,S,hx,hy,hi⟩
  obtain ⟨U,hU,hu,hU'⟩ := H.choose_spec
  exact (dif_pos H).trans (he y H.choose U x S i hU hu hx hy hU' hi)

end Code

end ShortRecords.Sample
