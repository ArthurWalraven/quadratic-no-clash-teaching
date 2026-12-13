import ShortRecords.Demands

open Finset NQT
open scoped Classical

noncomputable section

namespace ShortRecords

variable {q m N R r L C M : ℕ} {K : Type} [Field K]
  {S : Streams q m N}

def Checks (pass : Test R m) (χ : Key q m → Fin R) (U : Finset (Demand q m)) :=
  ∀ x ∈ U, pass (χ x.1) x.2.1 x.2.2

def Costly (C M : ℕ) (U : Finset (Demand q m)) :=
  Set.InjOn Prod.fst (↑U : Set (Demand q m)) ∧ ∃ t : ℕ, 0 < t ∧
    400*C*M*q ≤ #U*t ∧
    ∀ x ∈ U, 0 < x.2.2 ∧ x.2.2 ≤ q ∧ x.2.2*t^2 ≤ 2*q

variable [NeZero q]

def Guard (N C M : ℕ) (pass : Test R m) (χ : Key q m → Fin R) :=
  ∀ D : Report q m N, D.Encodable M → Costly C M D.demands → ¬ Checks pass χ D.demands

variable [NeZero L] {A : Law q m R r L K} {W : Finset (Word q m)} {e : Bool} {d : Step q}

theorem Held.distinct (h : Held A W S e) (hd : ∀ w ∈ W, tip w ≤ d) (hu : Uniform S d)
    {B : Finset (Probe q m N)} (hb : ∀ x ∈ B, Hits (cut S d) x)
    (hi : Set.InjOn (probeKey (cut S d)) B) :
    Set.InjOn (fun y : Word q m × Probe q m N => key (follow y.1 (S y.2.1)) y.2.2.1)
      (↑(W ×ˢ B) : Set (Word q m × Probe q m N)) := by
  rintro ⟨w,x⟩ hx ⟨z,y⟩ hy he
  obtain ⟨hw,hx⟩ := mem_product.mp hx
  obtain ⟨hz,hy⟩ := mem_product.mp hy
  obtain ⟨h₁,hx'⟩ := hits_above (hb x hx)
  obtain ⟨h₂,hy'⟩ := hits_above (hb y hy)
  change key (follow w (S x.1)) x.2.1 = key (follow z (S y.1)) y.2.1 at he
  have heq := key_step he
  have hl := hy'.1.later
  rw [← heq] at he hl
  obtain rfl := h.apart w hw z hz x.1 y.1 x.2.1 ((hd w hw).trans_lt h₁)
    ((hd z hz).trans_lt h₁) hx'.1.later hl he
  have h₃ := (splice_key w ((hd w hw).trans_lt h₁) hx'.1.later hl
    (h.uniform hw x.1 y.1)).mp he
  refine Prod.ext rfl ?_
  apply hi hx hy
  change key (suffix (S x.1) d) x.2.1 = key (suffix (S y.1) d) y.2.1
  rw [← heq]
  have hmd := hu x.1 y.1
  exact (splice_key Rec.emp h₁ hx'.1.later hl hmd).mpr
    ⟨fun a ha => h₃.1 a ((hd _ hw).trans_lt ha),
      fun b hb => h₃.2 b ((block_mono (hd _ hw)).trans_lt hb)⟩

theorem Held.band {t : ℕ} (h : Held A W S e) (hW : #W ≤ levels q)
    {c : Step q} (hc : ∀ w ∈ W, c ≤ tip w) (hd : ∀ w ∈ W, tip w ≤ d)
    (hu : Uniform S d) (h₁ : #(allPaid (cut S c)) ≤ 4*M) (h₂ : #(allPaid (cut S d)) = M)
    (ht : 0 < t) (ht' : t = 1 ∨ N*q*t^2 ≤ M)
    (hg : Guard N C M A.pass A.color) : #W*t ≤ 800*C*q := by
  subst M
  obtain ⟨B,hb,hb',hs,hi⟩ := short_probes (cut S d) t ht'
  let D : Report q m N := ⟨c,e,W,S,B⟩
  have hh (x) (hx : x ∈ B) := hits_above (hs x hx).1
  have enc : D.Encodable #(allPaid (cut S d)) :=
    ⟨hW,hb,h₁,fun w hw => ⟨hc _ hw,fun x hx =>
      ⟨h.mode _ hw _,(hd _ hw).trans_lt (hh _ hx).1,(hh _ hx).2.1.later⟩⟩⟩
  have hin : Set.InjOn (fun y => (D.query y).1) (↑(W ×ˢ B) : Set (Word q m × Probe q m N)) :=
    h.distinct hd hu (fun x hx => (hs _ hx).1) hi
  have hcard : #D.demands = #W*#B := by
    change #((W ×ˢ B).image D.query) = _
    rw [card_image_of_injOn (fun x hx y hy he => hin hx hy (congrArg Prod.fst he)),card_product]
  by_contra! hbad
  apply hg D enc
  · refine ⟨?_,t,ht,?_,?_⟩
    · intro u hu v hv he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
      exact congrArg D.query (hin hx hy he)
    · rw [hcard]
      calc
        _ ≤ 400*C*(2*#B)*q := by gcongr
        _ = 800*C*q*#B := by ring
        _ ≤ #W*t*#B := Nat.mul_le_mul_right _ hbad.le
        _ = _ := by ring
    · intro u hu
      obtain ⟨⟨w,x⟩,hx,rfl⟩ := mem_image.mp hu
      have hxb := (mem_product.mp hx).2
      have ha := (hh _ hxb).2.1
      exact ⟨Nat.sub_pos_of_lt ha.2.2.2.1,block_gap ha.2.2.1,(hs _ hxb).2⟩
  · intro u hu
    obtain ⟨⟨w,x⟩,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨hw,hx⟩ := mem_product.mp hx
    obtain ⟨hl,ha,hv⟩ := hh _ hx
    have hl' := (hd w hw).trans_lt hl
    have ha' : Adj (follow w (S x.1)) x.2.1 x.2.2.1 :=
      adj_high ha fun _ ha => (splice_high _ _ (hl'.trans_le ha)).symm
    exact (Law.follows (h.positive _ hw _) _ _ ha' _
      ((splice_high _ _ (hl'.trans ha.2.2.2.1)).trans hv)).1

end ShortRecords
