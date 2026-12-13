import Quadratic.Counts.Prefix

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic

abbrev Color (Γ K : Type) (k m : ℕ) := Γ → Rec k m → K

variable {Γ K : Type} {q k m N L M B C u : ℕ}

def Paid (D : Masks q k m K) (c : Color Γ K k m) (I : Finset Γ) (w : Rec k m) :=
  ∀ t, Rec.truncLt t w ≠ Rec.emp →
    ∃ b g, ∀ s ∈ I, ¬ D.hit b g (c s (Rec.truncLt t w))

def Pressure (D : Masks q k m K) (c : Color Γ K k m) (N : ℕ) :=
  ∀ I : Finset Γ, #I = anchors q → #(univ.filter (Paid D c I)) ≤ N

namespace Counts

variable [Field K] [Fintype K] [Fintype Γ] {D : Masks q k m K}

def tests (q m N : ℕ) := (univ : Finset (Fin N → Fin q × Fin m))

theorem tests_card (s : Size q k m N L u) : #(tests q m N) ≤ k^(11*N) := by
  have hh : q*m ≤ k^11 := by
    rw [s.copies]
    exact (Nat.mul_le_mul_right _ s.levels).trans_eq (by ring)
  simpa only [tests,card_univ,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    pow_mul] using Nat.pow_le_pow_left hh N

theorem charges (h : D.Good L M B C) (I : Finset Γ) (hi : #I = anchors q)
    (w : Fin N → Rec k m) (hw : Function.Injective w) (g : Fin N → Fin q × Fin m) :
    #(univ.filter fun c : Color Γ K k m => ∀ i, ∀ s ∈ I, ¬ D.hit (g i).1 (g i).2 (c s (w i))) *
      (k^256)^N ≤ Fintype.card (Color Γ K k m) := by
  let read (c : Color Γ K k m) (i : Fin N) (s : I) := c s.val (w i)
  have hs : Function.Surjective read := by
    intro b
    let B (i : Fin N) := Function.extend (fun s : I => s.val) (b i) (fun _ => 0)
    refine ⟨fun s => Function.extend w (fun i => B i s) (fun _ => 0),?_⟩
    funext i s
    dsimp only [read]
    rw [hw.extend_apply]
    exact Subtype.val_injective.extend_apply _ _ s
  refine independent I read (fun _ _ => rfl) hs _ (fun i => D.allowed {(g i).1} (fun _ => (g i).2))
    ?_ ?_
  · intro c hc i s
    have hh := (mem_filter.mp hc).2 i s.val s.property
    simpa [Masks.allowed,Masks.blocked,read] using hh
  intro i
  have hh := h.density {(g i).1} (Or.inl (card_singleton _)) (fun _ => (g i).2)
  simpa only [hi,card_singleton,mul_one] using hh

theorem pressure (s : Size q k m N L u) (hΓ : Fintype.card Γ ≤ k^(k^4))
    (h : D.Good L M B C) : ∃ c : Color Γ K k m, Pressure D c N := by
  let plans := names q Γ ×ˢ lists k m N ×ˢ tests q m N
  have hc : #plans < (k^256)^N := by
    rw [card_product,card_product]
    refine lt_of_le_of_lt (Nat.mul_le_mul (s.names_card hΓ)
      (Nat.mul_le_mul (lists_card s) (tests_card s))) ?_
    rw [←pow_add,←pow_add,←pow_mul]
    exact Nat.pow_lt_pow_right s.two (by have := s.npos; omega)
  let fail (p : Finset Γ × (Fin N → Rec k m) × (Fin N → Fin q × Fin m))
      (c : Color Γ K k m) := ∀ i, ∀ x ∈ p.1, ¬ D.hit (p.2.2 i).1 (p.2.2 i).2 (c x (p.2.1 i))
  have he (p) (hp : p ∈ plans) :
      #(univ.filter (fail p)) * (k^256)^N ≤ Fintype.card (Color Γ K k m) := by
    obtain ⟨hi,hp⟩ := mem_product.mp hp
    exact charges h _ (mem_filter.mp hi).2 _ (mem_filter.mp (mem_product.mp hp).1).2.1 _
  obtain ⟨c,hc⟩ := avoid plans fail hc he
  refine ⟨c,fun I hi => ?_⟩
  have ht (w) (hw : Paid D c I w) (t) : Paid D c I (Rec.truncLt t w) := by
    intro r
    rw [Rec.truncLt_truncLt]
    exact hw _
  by_contra! hbig
  obtain ⟨w,hw,hp⟩ := select _ ht hbig
  have hh (i : Fin N) : ∃ b g, ∀ x ∈ I, ¬ D.hit b g (c x (w i)) := by
    have hh := (hp i).2 k
    rw [Rec.truncLt_of_ht_le (Rec.ht_le_k _)] at hh
    exact hh (hp i).1
  choose b g hg using hh
  exact hc (I,w,fun i => (b i,g i)) (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,
    mem_product.mpr ⟨hw,mem_univ _⟩⟩) hg

end Counts

end Quadratic

end
