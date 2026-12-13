import ShortRecords.Gaps

open Finset NQT
open scoped Classical

noncomputable section

namespace ShortRecords

variable {q m N R r L C : ℕ} {K : Type} [Field K] [NeZero q]
  {S T : Streams q m N} {P w : Word q m} {i j c d : Step q}

def follow (w P : Word q m) := splice w P (tip w)

theorem follow_eq (h : w ≠ Rec.emp) (P : Word q m) :
    follow w P = Rec.merge (Rec.ht w) w P := by
  rw [follow,splice,tip_ht h]

theorem Law.follows [NeZero L] {A : Law q m R r L K} (h : w ∈ Qrow A.tree P) :
    A.Accept (follow w P) := by
  obtain ⟨_,hne,_,hc⟩ := mem_Qrow.mp h
  rw [follow_eq hne]
  exact A.mem_tree.mp hc

omit [NeZero q] in
theorem adj_high {P T : Word q m} (h : Adj P i j) (he : ∀ a, i ≤ a → P a = T a) :
    Adj T i j := by
  obtain ⟨hi,hj,hij,hlt,hm⟩ := h
  exact ⟨by rwa [← he i le_rfl],by rwa [← he j hlt.le],hij,hlt,
    fun a ha ha' => (he a ha.le).symm.trans (hm a ha ha')⟩

omit [NeZero q] in
theorem hits_above {x : Probe q m N} (h : Hits (cut S d) x) :
    d < x.2.1 ∧ Hits S x := by
  have hd : d < x.2.1 := suffix_lt h.1.1
  refine ⟨hd,adj_high h.1 (fun _ ha => suffix_high _ (hd.trans_le ha)),?_⟩
  exact (suffix_high _ (hd.trans h.1.2.2.2.1)).symm.trans h.2

structure Held [NeZero L] (A : Law q m R r L K) (W : Finset (Word q m))
    (S : Streams q m N) (e : Bool) : Prop where
  positive : ∀ w ∈ W, ∀ a, w ∈ Qrow A.tree (S a)
  mode : ∀ w ∈ W, ∀ a, later (S a) (tip w) ↔ e = true
  apart : ∀ w ∈ W, ∀ z ∈ W, ∀ a b i, tip w < i → tip z < i →
    later (S a) i → later (S b) i → key (follow w (S a)) i = key (follow z (S b)) i → w = z

theorem Held.mono [NeZero L] {A : Law q m R r L K} {W V : Finset (Word q m)} {e : Bool}
    (h : Held A W S e) (hv : V ⊆ W) : Held A V S e :=
  ⟨fun _ hw => h.positive _ (hv hw),fun _ hw => h.mode _ (hv hw),
    fun _ hw _ hz => h.apart _ (hv hw) _ (hv hz)⟩

theorem Held.uniform [NeZero L] {A : Law q m R r L K} {W : Finset (Word q m)} {e : Bool}
    (h : Held A W S e) (hw : w ∈ W) : Uniform S (tip w) :=
  fun a b => (h.mode _ hw a).trans (h.mode _ hw b).symm

abbrev Demand (q m : ℕ) := Key q m × Fin m × ℕ

structure Report (q m N : ℕ) where
  start : Step q
  mode : Bool
  columns : Finset (Word q m)
  streams : Streams q m N
  probes : Finset (Probe q m N)

namespace Report

def query (D : Report q m N) (y : Word q m × Probe q m N) : Demand q m :=
  (key (follow y.1 (D.streams y.2.1)) y.2.2.1,y.2.2.2.2,gap y.2)

def demands (D : Report q m N) : Finset (Demand q m) :=
  (D.columns ×ˢ D.probes).image D.query

def Encodable (D : Report q m N) (M : ℕ) : Prop :=
  #D.columns ≤ levels q ∧ #D.probes ≤ M ∧ #(allPaid (cut D.streams D.start)) ≤ 4*M ∧
  ∀ w ∈ D.columns, D.start ≤ tip w ∧ ∀ x ∈ D.probes,
    (later (D.streams x.1) (tip w) ↔ D.mode = true) ∧
    tip w < x.2.1 ∧ later (D.streams x.1) x.2.1

theorem determines {D E : Report q m N} {M : ℕ} (h : D.Encodable M) (h' : E.Encodable M)
    (hc : D.start = E.start) (he : D.mode = E.mode) (hw : D.columns = E.columns)
    (hp : D.probes = E.probes)
    (hs : settledList (cut D.streams D.start) = settledList (cut E.streams E.start)) :
    D.demands = E.demands := by
  unfold demands
  rw [← hw,← hp]
  apply image_congr
  rintro ⟨w,x⟩ hy
  obtain ⟨h₁,h₂⟩ := mem_product.mp hy
  obtain ⟨ht,h₃⟩ := h.2.2.2 w h₁
  obtain ⟨hm,hi,hl⟩ := h₃ x h₂
  obtain ⟨hm',_,hl'⟩ := (h'.2.2.2 w (hw ▸ h₁)).2 x (hp ▸ h₂)
  rw [← hc] at hs
  rw [← he] at hm'
  have hh : settle (follow w (D.streams x.1)) = settle (follow w (E.streams x.1)) :=
    settle_lower _ ht (hm.trans hm'.symm) (congrFun hs x.1)
  unfold query
  refine Prod.ext ?_ rfl
  obtain ⟨hv,ho⟩ := settle_eq.mp hh
  exact (key_paid ((later_high _ _ hi.le).mpr hl) ((later_high _ _ hi.le).mpr hl')).mpr
    ⟨fun _ _ => congrFun hv _,fun _ _ => ho _⟩

def cost (q m N M : ℕ) :=
  levels q * 2 * ((((m+1)^levels q + 1)^levels q) *
    ((N*(levels q*(levels q*m))+1)^M *
      (2^(q*N)*((N*(levels q+1))^N*(N*(levels q*m)+1)^(4*M)))))

theorem cover (q m N M : ℕ) [NeZero q] :
    Cover {D : Report q m N | D.Encodable M} demands (cost q m N M) := by
  let U := {D : Report q m N | D.Encodable M}
  have hw := Cover.small (D := U) (f := columns) (n := levels q) (fun _ h => h.1)
  have hp := Cover.small (D := U) (f := probes) (n := M) (fun _ h => h.2.1)
  have hs : Cover U (fun D => settledList (cut D.streams D.start))
      (2^(q*N)*((N*(levels q+1))^N*(N*(levels q*m)+1)^(4*M))) := by
    obtain ⟨B,hb,hs⟩ := settledList_cover
      (D := {S : Streams q m N | #(allPaid S) ≤ 4*M}) (M := 4*M) (fun _ h => h)
    exact ⟨B,hb,fun _ h => hs _ h.2.2.1⟩
  have hc := (Cover.of_card U (fun D => (D.start,D.mode))).pair (hw.pair (hp.pair hs))
  simp only [Probe,Step,Word,Rec,Fintype.card_prod,Fintype.card_fin,Fintype.card_option,
    Fintype.card_bool,Fintype.card_fun] at hc
  apply hc.determines
  intro D hd E he h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  obtain ⟨hw,h₃⟩ := Prod.mk.inj h₂
  obtain ⟨hp,hs⟩ := Prod.mk.inj h₃
  exact determines hd he (Prod.mk.inj h₁).1 (Prod.mk.inj h₁).2 hw hp hs

end Report

end ShortRecords
