import OrdinaryRecords.Packet
import ShortRecords.Table.Rectangle

/-!
# Constant-size messages from sparse incidences

A small set of marked keys needs one strongest occurrence per key. A large
one identifies a bounded list of versions. One more marked location then
specifies the cut in the chain belonging to the true version.
-/

open Finset
open scoped Classical

noncomputable section

namespace ShortRecords.Ordinary

variable {I I' J Y T V W : Type} {b D : ℕ}

lemma packet_post {f : I → J → Bool} (h : Packet f D D)
    (select : I' → I) (post : J → Bool → W) :
    Packet (fun θ i => post i (f (select θ) i)) D D := by
  obtain ⟨M,hm,hf⟩ := h
  refine ⟨fun U => (M U).image (fun y i => post i (y i)),?_,?_⟩
  · exact fun U => card_image_le.trans (hm U)
  intro θ S
  obtain ⟨U,hu,hc,y,hy,he⟩ := hf (select θ) S
  exact ⟨U,hu,hc,_,mem_image_of_mem _ hy,fun i hi => congrArg (post i) (he i hi)⟩

lemma strongest [Fintype I] (P : J → I → Prop) {S : Finset J} (hs : S.Nonempty)
    (nested : ∀ i ∈ S, ∀ j ∈ S, (∀ p, P i p → P j p) ∨ (∀ p, P j p → P i p)) :
    ∃ i ∈ S, ∀ j ∈ S, ∀ p, P i p → P j p := by
  let R (i : J) := univ.filter (P i)
  obtain ⟨i,hi,hmin⟩ := S.exists_min_image (fun j => (R j).card) hs
  refine ⟨i,hi,?_⟩
  intro j hj
  rcases nested i hi j hj with h|h
  · exact h
  have hsub : R j ⊆ R i :=
    fun p hp => mem_filter.mpr ⟨mem_univ _,h p (mem_filter.mp hp).2⟩
  have he := eq_of_subset_of_card_le hsub (hmin _ hj)
  intro p hp
  have hm : p ∈ R i := mem_filter.mpr ⟨mem_univ _,hp⟩
  rw [← he] at hm
  exact (mem_filter.mp hm).2

variable [Fintype T] [Fintype V] {A : T → V → Finset J}

/-- Choose the strongest observed mark at each of a prescribed set of keys. -/
lemma pick_keys (key : J → Y)
    (nest : ∀ i j, key i = key j →
      (∀ t g, i ∈ A t g → j ∈ A t g) ∨ (∀ t g, j ∈ A t g → i ∈ A t g))
    {M : Finset J} {B : Finset Y} (hb : B ⊆ M.image key) :
    ∃ U ⊆ M, U.image key = B ∧ #U ≤ #B ∧
      ∀ j ∈ M, key j ∈ B → ∃ i ∈ U, ∀ t g, i ∈ A t g → j ∈ A t g := by
  let F (y : B) := M.filter fun i => key i = y.val
  have hx (y : B) : ∃ i ∈ F y, ∀ j ∈ F y, ∀ p : T × V,
      i ∈ A p.1 p.2 → j ∈ A p.1 p.2 := by
    obtain ⟨i,hi,he⟩ := mem_image.mp (hb y.property)
    refine strongest (fun i (p : T × V) => i ∈ A p.1 p.2)
      ⟨i,mem_filter.mpr ⟨hi,he⟩⟩ ?_
    intro u hu v hv
    have e : key u = key v := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    exact (nest u v e).imp (fun h p => h p.1 p.2) (fun h p => h p.1 p.2)
  choose f hf using hx
  refine ⟨univ.image f,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp (hf y).1).1
  · ext y
    constructor
    · intro hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      obtain ⟨v,_,rfl⟩ := mem_image.mp hi
      rw [(mem_filter.mp (hf v).1).2]
      exact v.property
    intro hy
    let v : B := ⟨y,hy⟩
    exact mem_image.mpr ⟨f v,mem_image_of_mem _ (mem_univ _),(mem_filter.mp (hf v).1).2⟩
  · simpa only [card_univ,Fintype.card_coe] using card_image_le (s := univ) (f := f)
  intro j hj hkey
  let v : B := ⟨key j,hkey⟩
  refine ⟨f v,mem_image_of_mem _ (mem_univ _),?_⟩
  exact fun t g => (hf v).2 j (mem_filter.mpr ⟨hj,rfl⟩) (t,g)

omit [Fintype V] in
lemma cut_witness (chain : ∀ g t u, A t g ⊆ A u g ∨ A u g ⊆ A t g)
    (g : V) {M : Finset J} (hm : M.Nonempty) :
    ∃ i ∈ M, ∀ j ∈ M, ∀ t, i ∈ A t g → j ∈ A t g := by
  apply strongest (fun i t => i ∈ A t g) hm
  intro i _ j _
  by_cases h : ∀ t, i ∈ A t g → j ∈ A t g
  · exact Or.inl h
  push Not at h
  obtain ⟨t,hi,hj⟩ := h
  right
  intro u hu
  exact ((chain g t u).resolve_right (fun hs => hj (hs hu))) hi

def candidates (key : J → Y) (B : V → Y → Prop) (U : Finset J) : Finset V :=
  univ.filter fun g => ∀ i ∈ U, B g (key i)

lemma few_candidates (key : J → Y) {B : V → Y → Prop} (h : ¬Table.Rectangle b B)
    {U : Finset J} (hu : b ≤ #(U.image key)) : #(candidates key B U) < b := by
  by_contra! hbig
  obtain ⟨R,hr,hc⟩ := exists_subset_card_eq hu
  obtain ⟨G,hg,hc'⟩ := exists_subset_card_eq hbig
  refine h ⟨R,G,hc,hc',?_⟩
  intro g hmem y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (hr hy)
  exact (mem_filter.mp (hg hmem)).2 i hi

def closure (A : T → V → Finset J) (U : Finset J) (j : J) : Prop :=
  ∃ i ∈ U, ∀ t g, i ∈ A t g → j ∈ A t g

def cut (A : T → V → Finset J) (U : Finset J) (g : V) (j : J) : Prop :=
  ∀ t, U ⊆ A t g → j ∈ A t g

lemma rectangle_packet (hb : 0 < b) (hd : b + 1 ≤ D)
    (key : J → Y) {B : V → Y → Prop} (mark : ∀ t g i, i ∈ A t g → B g (key i))
    (chain : ∀ g t u, A t g ⊆ A u g ∨ A u g ⊆ A t g)
    (nest : ∀ i j, key i = key j →
      (∀ t g, i ∈ A t g → j ∈ A t g) ∨ (∀ t g, j ∈ A t g → i ∈ A t g))
    (h : ¬Table.Rectangle b B) :
    Packet (fun p : T × V => fun i : J => decide (i ∈ A p.1 p.2)) D D := by
  let decode (U : Finset J) : Finset (J → Bool) :=
    if b ≤ #(U.image key) then
      (candidates key B U).image (fun g j => decide (cut A U g j))
    else {fun j => decide (closure A U j)}
  refine ⟨decode,?_,?_⟩
  · intro U
    unfold decode
    split
    · rename_i hu
      exact card_image_le.trans ((few_candidates key h hu).le.trans
        ((Nat.le_of_lt hd).trans Nat.lt_two_pow_self.le))
    rw [card_singleton]
    exact Nat.one_le_two_pow
  rintro ⟨t,g⟩ S
  let M := S ∩ A t g
  by_cases hbig : b ≤ #(M.image key)
  · obtain ⟨B',hb',hc⟩ := exists_subset_card_eq hbig
    obtain ⟨U,hu,he,hsize,_⟩ := pick_keys key nest hb'
    have hm : M.Nonempty := card_pos.mp ((hb.trans_le hbig).trans_le card_image_le)
    obtain ⟨i,hi,hcut⟩ := cut_witness chain g hm
    let V' := insert i U
    have hv : V' ⊆ M := insert_subset hi hu
    have hbound : b ≤ #(V'.image key) := by
      rw [show V'.image key = insert (key i) (U.image key) from image_insert _ _ _,he,← hc]
      exact card_le_card (subset_insert _ _)
    have hmem : g ∈ candidates key B V' :=
      mem_filter.mpr ⟨mem_univ _,fun j hj => mark t g j (mem_inter.mp (hv hj)).2⟩
    have hcard : #V' ≤ D := (card_insert_le i U).trans (by omega)
    refine ⟨V',hv.trans inter_subset_left,hcard,(fun j => decide (cut A V' g j)),?_,?_⟩
    · rw [show decode V' = _ from if_pos hbound]
      exact mem_image_of_mem _ hmem
    intro j hj
    have eq : cut A V' g j ↔ j ∈ A t g :=
      ⟨fun hj' => hj' t (hv.trans inter_subset_right),
       fun hp u hw => hcut j (mem_inter.mpr ⟨hj,hp⟩) u (hw (mem_insert_self _ _))⟩
    simp [eq]
  obtain ⟨U,hu,he,hsize,hstrong⟩ := pick_keys key nest
    (Subset.rfl : M.image key ⊆ M.image key)
  refine ⟨U,hu.trans inter_subset_left,by omega,(fun j => decide (closure A U j)),?_,?_⟩
  · have hn : ¬ b ≤ #(U.image key) := by rwa [he]
    simp [decode,hn]
  intro j hj
  have eq : closure A U j ↔ j ∈ A t g := by
    constructor
    · rintro ⟨i,hi,hij⟩
      exact hij t g (mem_inter.mp (hu hi)).2
    intro hp
    have hm : j ∈ M := mem_inter.mpr ⟨hj,hp⟩
    exact hstrong j hm (mem_image_of_mem _ hm)
  simp [eq]

end ShortRecords.Ordinary
