import NearQuadraticTeaching.Finite
import ShortRecords.Interface

/-!
# Trace growth from the absence of a monochromatic rectangle
-/

open Finset
open scoped Classical

noncomputable section

namespace ShortRecords.Table

variable {J Y T V : Type} [Fintype T] [Fintype V] {b : ℕ}

def Rectangle (b : ℕ) (B : V → Y → Prop) : Prop :=
  ∃ (U : Finset Y) (G : Finset V), U.card = b ∧ G.card = b ∧ ∀ g ∈ G, ∀ y ∈ U, B g y

def traces (A : T → V → Finset J) : Finset (Finset J) :=
  univ.image fun p : T × V => A p.1 p.2

lemma realizes {A : T → V → Finset J} {S U : Finset J}
    (h : (traces A).Shatters S) (hu : U ⊆ S) :
    ∃ (t : T) (g : V), ∀ i ∈ S, i ∈ A t g ↔ i ∈ U := by
  obtain ⟨_, hm, he⟩ := h hu
  obtain ⟨⟨t,g⟩, _, rfl⟩ := mem_image.mp hm
  exact ⟨t,g, fun i hi => by rw [← he]; simp [hi]⟩

lemma distinct_keys {A : T → V → Finset J} {S : Finset J} (key : J → Y)
    (nest : ∀ i j, key i = key j →
      (∀ t g, i ∈ A t g → j ∈ A t g) ∨ (∀ t g, j ∈ A t g → i ∈ A t g))
    (h : (traces A).Shatters S) : Set.InjOn key S := by
  have aux : ∀ i ∈ S, ∀ j ∈ S, (∀ t g, i ∈ A t g → j ∈ A t g) → j = i := by
    intro i hi j hj hij
    obtain ⟨t,g,hg⟩ := realizes h (singleton_subset_iff.mpr hi)
    exact mem_singleton.mp ((hg j hj).mp (hij t g ((hg i hi).mpr (mem_singleton_self _))))
  intro i hi j hj he
  exact (nest i j he).elim (fun ha => (aux i hi j hj ha).symm) (aux j hj i hi)

/-- Hold the first half positive and request one extra positive in the second half.
Each of these incomparable patterns needs a different version. -/
lemma large_rectangle {A : T → V → Finset J} {B : V → Y → Prop} {S : Finset J}
    (key : J → Y) (mark : ∀ t g i, i ∈ A t g → B g (key i))
    (chain : ∀ g t u, A t g ⊆ A u g ∨ A u g ⊆ A t g)
    (hk : Set.InjOn key S) (hs : (traces A).Shatters S) (hb : 2 * b ≤ S.card) :
    Rectangle b B := by
  obtain ⟨U,hu,huc⟩ := exists_subset_card_eq (s := S) (n := b) (by omega)
  obtain ⟨W,hw,hwc⟩ := exists_subset_card_eq (s := S \ U) (n := b)
    (by rw [card_sdiff_of_subset hu]; omega)
  have ws : ∀ i ∈ W, i ∈ S := fun _ hi => (mem_sdiff.mp (hw hi)).1
  have wu : ∀ i ∈ W, i ∉ U := fun _ hi => (mem_sdiff.mp (hw hi)).2
  obtain ⟨t₀,g₀,_⟩ := realizes hs hu
  let : Nonempty T := ⟨t₀⟩
  let : Nonempty V := ⟨g₀⟩
  have hf : ∀ i ∈ W, ∃ t g, ∀ j ∈ S, j ∈ A t g ↔ j ∈ insert i U :=
    fun i hi => realizes hs (insert_subset (ws i hi) hu)
  choose! t g hg using hf
  have aux : ∀ i ∈ W, ∀ j ∈ W, A (t i) (g i) ⊆ A (t j) (g j) → i = j := by
    intro i hi j hj h
    have him := (hg i hi i (ws i hi)).mpr (mem_insert_self _ _)
    exact (mem_insert.mp ((hg j hj i (ws i hi)).mp (h him))).resolve_right (wu i hi)
  have hinj : Set.InjOn g W := by
    intro i hi j hj e
    rcases chain (g i) (t i) (t j) with hh|hh
    · exact aux i hi j hj (by rwa [← e])
    · exact (aux j hj i hi (by rwa [← e])).symm
  refine ⟨U.image key, W.image g, (card_image_of_injOn (hk.mono hu)).trans huc,
    (card_image_of_injOn hinj).trans hwc, ?_⟩
  intro v hv y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact mark (t i) (g i) j ((hg i hi j (hu hj)).mpr (mem_insert_of_mem hj))

lemma trace_bound [Fintype J] {A : T → V → Finset J} {B : V → Y → Prop}
    (key : J → Y) (mark : ∀ t g i, i ∈ A t g → B g (key i))
    (chain : ∀ g t u, A t g ⊆ A u g ∨ A u g ⊆ A t g)
    (nest : ∀ i j, key i = key j →
      (∀ t g, i ∈ A t g → j ∈ A t g) ∨ (∀ t g, j ∈ A t g → i ∈ A t g))
    (h : ¬ Rectangle b B) : (traces A).card ≤ (Fintype.card J + 1)^(2*b) := by
  refine (traces A).card_le_card_shatterer.trans
    ((card_le_card ?_).trans (NQT.card_filter_card_le (2*b)))
  intro S hs
  have hs' := mem_shatterer.mp hs
  refine mem_filter.mpr ⟨mem_univ _, le_of_not_gt fun hbig => h ?_⟩
  exact large_rectangle key mark chain (distinct_keys key nest hs') hs' hbig.le

lemma postprocess {I Z : Type} [Fintype I] [DecidableEq Z] (A : T → V → Finset J) (f : I → Z)
    (D : Finset J → Z) (hf : ∀ i, ∃ t g, f i = D (A t g)) :
    (univ.image f).card ≤ (traces A).card := by
  refine (card_le_card (t := (traces A).image D) ?_).trans card_image_le
  intro z hz
  obtain ⟨i, _, rfl⟩ := mem_image.mp hz
  obtain ⟨t,g,he⟩ := hf i
  exact mem_image.mpr ⟨A t g, mem_image.mpr ⟨(t,g), mem_univ _, rfl⟩, he.symm⟩

variable {k m R C : ℕ}

lemma pass_count (hC : 2 * b ≤ C) (pass : Test R m)
    (mono : ∀ c g s u, s ≤ u → pass c g s → pass c g u)
    (h : ¬Rectangle b (fun g c => ¬pass c g 0)) (c : J → Fin R) (t : J → ℕ)
    [Fintype J] :
    #(univ.image fun hg : Fin k × Fin m =>
      fun i : J => decide (pass (c i) hg.2 (hg.1.val + 1 - t i))) ≤
        (Fintype.card J + 1)^C := by
  let A (a : Fin k) (g : Fin m) :=
    univ.filter fun i : J => ¬pass (c i) g (a.val + 1 - t i)
  have ha (a : Fin k) g i : i ∈ A a g ↔ ¬pass (c i) g (a.val + 1 - t i) := by
    simp [A]
  have mark : ∀ a g i, i ∈ A a g → ¬ pass (c i) g 0 :=
    fun a g i hi hp => (ha a g i).mp hi (mono _ _ _ _ (Nat.zero_le _) hp)
  have chain (g : Fin m) (a a' : Fin k) : A a g ⊆ A a' g ∨ A a' g ⊆ A a g := by
    have aux (x y : Fin k) (he : x.val ≤ y.val) : A y g ⊆ A x g := by
      intro i hi
      apply (ha x g i).mpr
      exact fun hp => (ha y g i).mp hi (mono _ _ _ _ (by omega) hp)
    exact (le_total a.val a'.val).elim (fun e => Or.inr (aux a a' e))
      (fun e => Or.inl (aux a' a e))
  have aux (i j : J) (e : c i = c j) (ht : t i ≤ t j) (a : Fin k) (g : Fin m)
      (hi : i ∈ A a g) : j ∈ A a g := by
    rw [ha, ← e]
    exact fun hp => (ha a g i).mp hi (mono _ _ _ _ (by omega) hp)
  refine (postprocess A _ (fun U i => decide (i ∉ U)) ?_).trans
    ((trace_bound c mark chain ?_ h).trans (Nat.pow_le_pow_right (by omega) hC))
  · rintro ⟨a,g⟩
    exact ⟨a,g, funext fun i => by simp [ha]⟩
  · intro i j e
    exact (le_total (t i) (t j)).imp (aux i j e) (aux j i e.symm)

lemma cube_count {K : Type} [Field K] {r : ℕ} (hC : 2 * b ≤ C)
    (F : Fin m → Cube K r)
    (h : ¬Rectangle b (fun g y => y ∈ cube (F g))) (pick : Fin m → Fin m)
    (y : J → K) [Fintype J] :
    #(univ.image fun g : Fin m => fun i : J => decide (y i ∈ cube (F (pick g)))) ≤
      (Fintype.card J + 1)^C := by
  let A (_ : Unit) (g : Fin m) := univ.filter fun i => y i ∈ cube (F g)
  have mark : ∀ u g i, i ∈ A u g → y i ∈ cube (F g) :=
    fun _ _ _ hi => (mem_filter.mp hi).2
  refine (postprocess A _ (fun U i => decide (i ∈ U)) ?_).trans
    ((trace_bound y mark (fun _ _ _ => Or.inl Subset.rfl) ?_ h).trans
      (Nat.pow_le_pow_right (by omega) hC))
  · exact fun g => ⟨(),pick g, funext fun i => by simp [A]⟩
  · intro i j e
    left
    intro u g hi
    simp [A, ← e, mark u g i hi]

end ShortRecords.Table
