import ShortRecords.Dyadic

open Finset NQT
open scoped Classical

noncomputable section

namespace ShortRecords

theorem Cover.power {α β : Type} [Fintype α] {D : Set α} {f : α → β} {n N : ℕ}
    (hn : 0 < N)
    (h : Cover {S : Fin N → α | ∀ i, S i ∈ D} (fun S i => f (S i)) (n^N)) :
    Cover D f n := by
  obtain ⟨U,hu,h⟩ := h
  let V := (univ.filter fun x => x ∈ D).image f
  refine ⟨V,?_,fun x hx => mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩
  have sub : Fintype.piFinset (fun _ : Fin N => V) ⊆ U := by
    intro g hg
    have hs (i : Fin N) : ∃ a ∈ D, f a = g i := by
      obtain ⟨a,ha,he⟩ := mem_image.mp (Fintype.mem_piFinset.mp hg i)
      exact ⟨a,(mem_filter.mp ha).2,he⟩
    choose S hS he using hs
    exact (funext he : (fun i => f (S i)) = g) ▸ h S hS
  have hv := (card_le_card sub).trans hu
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin] at hv
  exact (Nat.pow_le_pow_iff_left hn.ne').mp hv

variable {q m N R r L C : ℕ} {K : Type} [Field K] [NeZero q] [NeZero L]
  {w z P T : Word q m} {A : Law q m R r L K} {W : Finset (Word q m)}
  {D : Set (Word q m)} {e : Bool}

def edge (w : Word q m) := (block (tip w)).val + 1

def Match (e : Bool) (z P T : Word q m) : Prop :=
  if e then
    (∀ a, a ≤ tip z → visible P a = visible T a) ∧
    prior P (block (tip z)).val = prior T (block (tip z)).val
  else prior P (edge z) = prior T (edge z)

/-- The selected positive columns can be distinguished from their trajectories,
even if the compared continuations are different. -/
structure Anchors (A : Law q m R r L K) (D : Set (Word q m))
    (W : Finset (Word q m)) (e : Bool) : Prop where
  positive : ∀ w ∈ W, ∀ P ∈ D, w ∈ Qrow A.tree P
  mode : ∀ w ∈ W, ∀ P ∈ D, later P (tip w) ↔ e = true
  distinct : ∀ w ∈ W, ∀ z ∈ W, ∀ P ∈ D, ∀ T ∈ D,
    tip w ≤ tip z → Match e z (follow w P) (follow z T) → w = z

theorem Anchors.sub {V : Finset (Word q m)} {E : Set (Word q m)}
    (h : Anchors A D W e) (hV : V ⊆ W) (hE : E ⊆ D) : Anchors A E V e :=
  ⟨fun _ hw _ hp => h.positive _ (hV hw) _ (hE hp),
    fun _ hw _ hp => h.mode _ (hV hw) _ (hE hp),
    fun _ hw _ hz _ hp _ ht => h.distinct _ (hV hw) _ (hV hz) _ (hE hp) _ (hE ht)⟩

theorem Anchors.apart (h : Anchors A D W e) (hw : w ∈ W) (hz : z ∈ W)
    (hp : P ∈ D) (ht : T ∈ D) (hle : tip w ≤ tip z)
    {i : Step q} (hi : tip z < i) (hl : later P i) (hl' : later T i)
    (hk : key (follow w P) i = key (follow z T) i) : w = z := by
  apply h.distinct _ hw _ hz _ hp _ ht hle
  have he := (key_eq.mp hk).1
  unfold Match
  split_ifs with hmode
  · have hh := (key_paid ((later_high _ _ (hle.trans hi.le)).mpr hl)
      ((later_high _ _ hi.le).mpr hl')).mp hk
    exact ⟨fun a ha => hh.1 a (ha.trans hi.le),prior_mono he (block_mono hi.le)⟩
  · have hb : block (tip z) < block i := by
      rcases (block_mono hi.le).lt_or_eq with hh|hh
      · exact hh
      obtain ⟨j,hj,hij,hj'⟩ := hl'
      exact (hmode ((h.mode _ hz _ ht).mp ⟨j,hj.trans hh.symm,hi.trans hij,hj'⟩)).elim
    exact prior_mono he hb

theorem Anchors.held (h : Anchors A D W e) {S : Streams q m N} (hs : ∀ a, S a ∈ D) :
    Held A W S e where
  positive := fun _ hw a => h.positive _ hw _ (hs a)
  mode := fun _ hw a => h.mode _ hw _ (hs a)
  apart := by
    intro w hw z hz a b i hi hj hl hl' he
    rcases le_total (tip w) (tip z) with hle|hle
    · exact h.apart hw hz (hs a) (hs b) hle hj hl hl' he
    · exact (h.apart hz hw (hs b) (hs a) hle hi hl' hl he.symm).symm

theorem match_of_prior {t : ℕ} (ht : edge z ≤ t) (h : prior P t = prior T t) :
    Match e z P T := by
  unfold Match
  split
  · refine ⟨fun a ha => ?_,prior_mono h (le_trans (Nat.le_succ _) ht)⟩
    exact (prior_eq.mp h).1 a (lt_of_lt_of_le (Nat.lt_succ_of_le (block_mono ha)) ht)
  · exact prior_mono h ht

theorem Anchors.inj (h : Anchors A D W e) (hp : P ∈ D)
    {t : ℕ} (ht : ∀ w ∈ W, edge w ≤ t) :
    Set.InjOn (fun w => prior (follow w P) t) W := by
  intro w hw z hz he
  rcases le_total (tip w) (tip z) with hle|hle
  · exact h.distinct _ hw _ hz _ hp _ hp hle (match_of_prior (ht _ hz) he)
  · exact (h.distinct _ hz _ hw _ hp _ hp hle (match_of_prior (ht _ hw) he.symm)).symm

theorem Anchors.suffixes {A : Law q (versions q) R r L K}
    {W : Finset (Word q (versions q))} {D : Set (Word q (versions q))}
    (h : Anchors A D W e) (hq : 2 ≤ q) (hu : unitLog q ≤ q)
    (hg : Regular (q := q) C A.pass A.color) (hn : #W ≤ levels q)
    (hv : anchorCount q C ≤ #W) {w : Word q (versions q)}
    (hw : w ∈ W) (ht : ∀ x ∈ W, tip x ≤ tip w) :
    Cover D (fun P => settle (suffix P (tip w))) (2^(16*q)) := by
  apply Cover.power (samples_pos hq)
  rw [← pow_mul,show 16*q*samples q = 16*(samples q*q) by ring]
  let E := {S : Streams q (versions q) (samples q) | ∀ i, S i ∈ D}
  let U := (fun S => cut S (tip w)) '' E
  obtain ⟨B,hb,hB⟩ := small_suffixes (D := U) hq hu (by
    rintro _ ⟨S,hs,rfl⟩
    exact (h.held hs).reduced hq hn hg hv hw ht)
  exact ⟨B,hb,fun S hS => hB _ ⟨S,hS,rfl⟩⟩

end ShortRecords
