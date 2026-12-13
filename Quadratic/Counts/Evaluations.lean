import Quadratic.Counts.Basis

open Finset Filter NQT Module
open scoped Classical

noncomputable section

namespace Quadratic

abbrev BatchTest (Γ K : Type) (L : ℕ) := Γ → (Fin L → K) → K
abbrev Schedule (q m L : ℕ) := (Fin L → Fin q) × (Fin L → Fin m)

variable {Γ K : Type} {q k m N L M B C u : ℕ}

def Avoids (D : Masks q k m K) (g : Schedule q m L) (x : K) :=
  ∀ j, ¬ D.hit (g.1 j) (g.2 j) x

def Survives (D : Masks q k m K) (P : BatchTest Γ K L) (I : Finset Γ) (z : Fin L → K) :=
  ∃ g : Schedule q m L, Function.Injective g.1 ∧ ∀ s ∈ I, Avoids D g (P s z)

structure GoodTest [Field K] [Fintype K] (D : Masks q k m K) (P : BatchTest Γ K L) : Prop where
  line : ∀ s (z : Fin L → K) i, ∃ a : K × K,
    ∀ w, (∀ j, j ≠ i → z j = w j) → P s w = affine a (w i)
  short : ∀ I : Finset Γ, #I = anchors q → #(univ.filter (Survives D P I)) ≤ 2^(400*L)

namespace Counts

open ShortRecords.Polynomial

variable [Field K] [Fintype K] [Fintype Γ] {D : Masks q k m K}

omit [Fintype Γ] in
theorem avoids_card (h : D.Good L M B C) (hL : 0 < L)
    (g : Schedule q m L) (hg : Function.Injective g.1) :
    (#(univ.filter (Avoids D g)))^(anchors q) * k^(256*L) ≤ (Fintype.card K)^(anchors q) := by
  let T := univ.image g.1
  let f := Function.extend g.1 g.2 (fun _ => g.2 ⟨0,hL⟩)
  have hc : #T = L := by simp [T,card_image_of_injective _ hg]
  have he : univ.filter (Avoids D g) = D.allowed T f := by
    ext x
    rw [Masks.allowed,mem_filter,mem_filter]
    simp only [Masks.blocked,T,Avoids,mem_univ,true_and]
    constructor
    · rintro hx ⟨b,hb,hh⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      rw [show f (g.1 i) = g.2 i from hg.extend_apply _ _ _] at hh
      exact hx i hh
    exact fun hx i hi => hx ⟨g.1 i,mem_image_of_mem _ (mem_univ _),
      by rw [show f (g.1 i) = g.2 i from hg.extend_apply _ _ _]; exact hi⟩
  have hh := h.density T (Or.inr hc) f
  rwa [he,← hc]

abbrev Coins (Γ K : Type) [Field K] (L : ℕ) := Γ → Dual K (Features K L)

def eval (c : Coins Γ K L) (s : Γ) (z : Fin L → K) := c s (tensor z)

theorem trials [Fintype (Coins Γ K L)] (h : D.Good L M B C) (hL : 0 < L) (I : Finset Γ) (hi : #I = anchors q)
    (z : Fin N → Fin L → K) (hz : LinearIndependent K (fun i => tensor (z i)))
    (g : Fin N → Schedule q m L) (hg : ∀ i, Function.Injective (g i).1) :
    #(univ.filter fun c : Coins Γ K L => ∀ i, ∀ s ∈ I, Avoids D (g i) (eval c s (z i))) *
      (k^(256*L))^N ≤ Fintype.card (Coins Γ K L) := by
  let read (c : Coins Γ K L) (i : Fin N) (s : I) := eval c s.val (z i)
  have hs : Function.Surjective read := by
    intro b
    choose f hf using fun s : I => interpolate hz (fun i => b i s)
    refine ⟨Function.extend (fun s : I => s.val) f (fun _ => 0),?_⟩
    funext i s
    dsimp only [read,eval]
    rw [Subtype.val_injective.extend_apply]
    exact hf s i
  exact independent I read (fun _ _ => rfl) hs _ (fun i => univ.filter (Avoids D (g i)))
    (fun c hc i s => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2 i s.val s.property⟩)
    (fun i => by rw [hi]; exact avoids_card h hL (g i) (hg i))

end Counts

end Quadratic

end
