import MutualTests.Encode
import MutualTests.Growth

/-!
# Trace growth from the three sampled locations

The first anchor is a positive. It is the only possible point with an empty
record, which is not an input of the answer table. No extra bit is needed.
-/

open Finset NQT

namespace MutualTests

variable {σ : Params} {k m h : ℕ} {T : Finset (Rec k m)}

/-- Records queried by this triple, with the empty record used as a dummy. -/
noncomputable def query (T : Finset (Rec k m)) (h : ℕ) (a b z c : Pt σ m h) :=
  (feature T h a b z c).getD Rec.emp

theorem query_iff (hT : IsRecTree T) (hk : h ≤ k) (P : Rec k m)
    (a b z c : Pt σ m h) (hne : c ≠ a) :
    query T h a b z c ∈ Qrow T P ↔ predict T P (feature T h a b z c) ≠ none := by
  unfold query
  cases hw : feature T h a b z c with
  | none => simp [mem_Qrow, predict]
  | some w =>
    obtain ⟨hm, _, he⟩ := feature_mem hT hk hw
    have hn : w ≠ Rec.emp := fun hw => hne (he hw)
    simp [mem_Qrow, hm, hn, predict, tableEntry_ne_none_iff]

private noncomputable def recover (T : Finset (Rec k m)) (h : ℕ) (S : Finset (Pt σ m h))
    (a b z : Pt σ m h) (W : Finset (Rec k m)) :=
  S.filter fun c => c = a ∨ query T h a b z c ∈ W

private theorem recover_trace (hT : IsRecTree T) (hk : h ≤ k) (r : Pt σ m h)
    (S A : Finset (Pt σ m h)) (he : S ∩ concept σ T h r = A) (hn : A.Nonempty) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ z ∈ S, ∃ P,
      recover T h S a b z (S.image (query T h a b z) ∩ Qrow T P) = A := by
  have ha : A ⊆ S := he ▸ inter_subset_left
  have hpos (c) (hc : c ∈ A) : recd σ T h r c ≠ none :=
    mem_concept.1 (mem_inter.1 (he.symm ▸ hc)).2
  obtain ⟨a, haa, b, hb, z, hz, P, _, hfit⟩ := encode hT hk r S A ha hn hpos
  refine ⟨_, ha haa, _, ha hb, _, hz, P, ?_⟩
  ext c
  rw [recover, mem_filter]
  constructor
  · rintro ⟨hc, rfl | hw⟩
    · exact haa
    by_cases hne : c = a
    · exact hne ▸ haa
    have hq := (query_iff hT hk P a b z c hne).1 (mem_inter.1 hw).2
    rcases hfit c hc with heq | ⟨heq, _⟩
    · rw [← he]
      exact mem_inter.2 ⟨hc, mem_concept.2 (heq ▸ hq)⟩
    · exact absurd heq hq
  · intro hc
    refine ⟨ha hc, ?_⟩
    by_cases hne : c = a
    · exact .inl hne
    refine .inr (mem_inter.2 ⟨mem_image_of_mem _ (ha hc), (query_iff hT hk P a b z c hne).2 ?_⟩)
    rcases hfit c (ha hc) with heq | ⟨_, hcn⟩
    · rw [heq]
      exact hpos c hc
    · exact absurd hc hcn

theorem trace_bound (hT : IsRecTree T) (hk : h ≤ k)
    (S : Finset (Pt σ m h)) (q : ℕ)
    (hq : ∀ D : Finset (Rec k m), #D ≤ #S → #(traces (Qcls T) D) ≤ q) :
    #(traces (cls σ T h) S) ≤ 1 + #S ^ 3 * q := by
  let keys := S ×ˢ (S ×ˢ S)
  let outputs (u : Pt σ m h × Pt σ m h × Pt σ m h) :=
    (traces (Qcls T) (S.image (query T h u.1 u.2.1 u.2.2))).image
      (recover T h S u.1 u.2.1 u.2.2)
  have hc : traces (cls σ T h) S ⊆ insert ∅ (keys.biUnion outputs) := by
    intro A hA
    obtain ⟨x, hx, he⟩ := mem_image.1 hA
    obtain ⟨r, rfl⟩ := mem_cls.1 hx
    rcases A.eq_empty_or_nonempty with hem | hn
    · exact mem_insert.2 (Or.inl hem)
    obtain ⟨a, ha, b, hb, z, hz, P, hp⟩ := recover_trace hT hk r S A he hn
    apply mem_insert_of_mem
    exact mem_biUnion.2 ⟨(a, b, z), mem_product.2 ⟨ha, mem_product.2 ⟨hb, hz⟩⟩,
      mem_image.2 ⟨_, mem_image.2 ⟨Qrow T P, mem_image_of_mem _ (mem_univ P), rfl⟩, hp⟩⟩
  have ho : ∀ u ∈ keys, #(outputs u) ≤ q := fun _ _ =>
    card_image_le.trans (hq _ card_image_le)
  have hs : #(keys.biUnion outputs) ≤ #S ^ 3 * q := by
    refine card_biUnion_le.trans ?_
    have hl := sum_le_card_nsmul keys (fun u => #(outputs u)) q ho
    simpa only [smul_eq_mul, keys, card_product, pow_succ, pow_zero, one_mul, mul_assoc] using hl
  exact (card_le_card hc).trans ((card_insert_le _ _).trans (by omega))

theorem vcDim_cls_le (hT : IsRecTree T) (hk : h ≤ k) :
    (cls σ T h).vcDim ≤ 64 * ((Qcls T).vcDim + 1) :=
  vcDim_of_cubic _ _ (trace_bound hT hk)

end MutualTests
