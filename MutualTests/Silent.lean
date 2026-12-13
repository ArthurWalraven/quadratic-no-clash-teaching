import MutualTests.Teaching
import TeachingOrders.Order

/-!
# Counting rows with short tests

Use as eligible rivals exactly the rows that disagree with the proposed
tests. The chain inequality says that a short test set must miss an entire
type of replacement. In a fiber of any one type, a Hamming line gives a clique
of agreements.
-/

open Finset NQT
open TeachingOrders (tally tally_def tally_mono tally_union tally_exists tally_prod tally_prod'
  boundSum filter_card_eq_tally)

namespace MutualTests

theorem tally_preimage {V α : Type*} [Fintype V] [DecidableEq α]
    {f : V → α} (hf : Function.Injective f) {S : Finset α} (h : S ⊆ univ.image f) :
    tally (fun x => f x ∈ S) = S.card := by
  have he : (univ.image f).filter (fun x => x ∈ S) = S := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2, fun hx => ⟨h hx, hx⟩⟩
  rw [← filter_card_eq_tally f hf, he]

variable {σ : Params} {k m : ℕ}

/-- An abstract relation on rows suffices. The complement of its outgoing
neighbors at each selected row must fail the replacement condition. -/
theorem bound_unavailable (σ : Params) (m t : ℕ) :
    ∀ (h : ℕ) (R : Pt σ m h → Pt σ m h → Prop) (P : Pt σ m h → Prop),
      (∀ x, P x → ¬ Available h x (fun y => ¬ R x y)) → ¬ Clique t R P →
      σ.B * tally P ≤ (t * (1 + h * m)) * Fintype.card (Pt σ m h) := by
  intro h
  induction h with
  | zero =>
    intro R P hmiss hfree
    have hu : tally P ≤ t := le_of_not_gt fun h => hfree (clique_of_large h
      fun x y hx _ _ => not_not.mp fun hn => hmiss x hx ⟨y, hn⟩)
    have hc : Fintype.card (Pt σ m 0) = σ.B := Fintype.card_fin σ.B
    rw [hc, zero_mul, add_zero, mul_one, mul_comm t]
    exact Nat.mul_le_mul_left _ hu
  | succ h ih =>
    intro R P hmiss hfree
    let L (x : Grp σ m h × Pt σ m h) :=
      P x ∧ ¬ Available h x.2 (fun z => ¬ R x (ptMk x.1 z))
    let F (x : Grp σ m h × Pt σ m h) (g : Fin m) :=
      P x ∧ ∀ w, role w x.1 = some (some (x.2, g)) → R x (ptMk w x.2)
    let Q (x : Grp σ m h × Pt σ m h) := ∃ g, F x g
    have hu : tally P ≤ tally L + tally Q := by
      refine le_trans (tally_mono ?_) (tally_union L Q)
      rintro ⟨v, y⟩ hp
      by_cases ha : Available h y (fun z => ¬ R (ptMk v y) (ptMk v z))
      · right
        by_contra hn
        apply hmiss _ hp
        refine ⟨ha, fun g => ?_⟩
        by_contra hg
        exact hn ⟨g, hp, fun w hw => not_not.mp (fun h => hg ⟨w, hw, h⟩)⟩
      · exact Or.inl ⟨hp, ha⟩
    have hL : σ.B * tally L ≤
        Fintype.card (Grp σ m h) * ((t * (1 + h * m)) * Fintype.card (Pt σ m h)) := by
      rw [tally_prod]
      apply boundSum
      intro v
      refine ih (fun y z => R (ptMk v y) (ptMk v z)) _ (fun y hy => hy.2) ?_
      intro ht
      exact hfree (ht.map (ptMk v) (fun _ _ he => (ptMk_inj.1 he).2)
        (fun _ hy => hy.1) (fun _ _ _ _ hr => hr))
    have hQ : σ.B * tally Q ≤
        Fintype.card (Pt σ m h) * (m * (t * Fintype.card (Grp σ m h))) := by
      rw [tally_prod']
      apply boundSum
      intro y
      unfold Q
      refine (Nat.mul_le_mul_left _ (tally_exists _)).trans ?_
      conv_rhs => lhs; rw [← Fintype.card_fin m]
      apply boundSum
      intro g
      by_contra! hlarge
      have ht := role_clique σ (y, g) (fun v => F (v, y) g) hlarge
      exact hfree (ht.map (fun v => ptMk v y) (fun _ _ he => (ptMk_inj.1 he).1)
        (fun _ hv => hv.1) (fun _ w hv _ hr => hv.2 w hr))
    have hc : Fintype.card (Pt σ m (h + 1)) =
        Fintype.card (Grp σ m h) * Fintype.card (Pt σ m h) :=
      Fintype.card_prod _ _
    rw [hc]
    refine (Nat.mul_le_mul_left _ hu).trans ?_
    rw [mul_add]
    exact (add_le_add hL hQ).trans (by ring_nf; exact le_rfl)

section Class

variable {α : Type*} [DecidableEq α]

/-- Row `y` agrees with `x` on all locations selected at `x`. -/
def Agrees (tests : Finset α → Finset α) (x y : Finset α) : Prop :=
  y ∩ tests x = x ∩ tests x

/-- Uniform teaching cost and an integral bound on clique-free subsets.
The tests need to be short only on the subset itself. -/
structure Forces (C : Finset (Finset α)) (t r B E : ℕ) : Prop where
  nonempty : C.Nonempty
  full : ∀ x ∈ C, teachingDim C x = r
  small : ∀ (tests : Finset α → Finset α) (S : Finset (Finset α)), S ⊆ C →
    (∀ x ∈ S, (tests x).card < r) → ¬ Clique t (Agrees tests) (fun x => x ∈ S) →
    B * S.card ≤ E * C.card

end Class

/-- Before padding the exceptional fraction is at most `t * (1 + h*m)/B`. -/
theorem forces_cls (σ : Params) (t : ℕ) {T : Finset (Rec k m)} (hT : IsRecTree T) (hE : ExtHyp T)
    {h : ℕ} (hk : h ≤ k) :
    Forces (cls σ T h) t (h + 1) σ.B (t * (1 + h * m)) := by
  refine ⟨⟨_, mem_cls.2 ⟨(Pt.instNonempty σ m h).some, rfl⟩⟩,
    fun _ hx => teachingDim_cls hT hE hk hx, ?_⟩
  intro tests S hs hshort hfree
  let f := concept σ T h
  have hf : Function.Injective f := concept_inj hT hE hk
  let R (x y) := Agrees tests (f x) (f y)
  let P (x) := f x ∈ S
  have hmiss : ∀ x, P x → ¬ Available h x (fun y => ¬ R x y) := by
    intro x hx ha
    have sep : Separates T h x (fun y => ¬ R x y) (tests (f x)) := by
      intro y hy he
      apply hy
      apply inter_eq_inter_iff.2
      intro c hc
      rw [mem_concept, mem_concept]
      exact he c hc
    have := lower_aux hT hE h hk x _ ha _ sep (h + 1) (by omega) le_rfl
    have := hshort _ hx
    omega
  have hn : ¬ Clique t R P := fun ht =>
    hfree (ht.map f hf (fun _ hx => hx) (fun _ _ _ _ hr => hr))
  have he : #(cls σ T h) = Fintype.card (Pt σ m h) := by
    rw [cls, card_image_of_injective _ hf, card_univ]
  rw [he, ← tally_preimage hf hs]
  exact bound_unavailable σ m t h R P hmiss hn

end MutualTests
