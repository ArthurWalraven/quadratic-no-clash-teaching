import Quadratic.Counts.Evaluations

/-!
A single polynomial per name suffices. We count the field-valued strings
admitting any injective schedule of L checking blocks, so a change of window
or of checking versions requires no new family of polynomials.
-/

open Finset Filter NQT Module
open scoped Classical

noncomputable section

namespace Quadratic.Counts

open ShortRecords.Polynomial

variable {Γ K : Type} [Field K] [Fintype K] [Fintype Γ]
    {q k m N L M B C u : ℕ} {D : Masks q k m K}

def strings (K : Type) [Field K] [Fintype K] (L N : ℕ) :=
  univ.filter fun z : Fin N → Fin L → K => LinearIndependent K (fun i => tensor (z i))

def schedules (q m L N : ℕ) :=
  univ.filter fun g : Fin N → Schedule q m L => ∀ i, Function.Injective (g i).1

theorem plans_card (s : Size q k m N L u) (hΓ : Fintype.card Γ ≤ k^(k^4))
    (hK : Fintype.card K ≤ k^61) :
    #(names q Γ ×ˢ strings K L N ×ˢ schedules q m L N) < (k^(256*L))^N := by
  have hz : #(strings K L N) ≤ (k^(61*L))^N := by
    refine (card_filter_le _ _).trans ?_
    rw [card_univ,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hK _) _
  have hg : #(schedules q m L N) ≤ (k^(11*L))^N := by
    refine (card_filter_le _ _).trans ?_
    simp only [Schedule,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod]
    rw [←mul_pow,pow_mul,s.copies]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left
      ((Nat.mul_le_mul_right _ s.levels).trans_eq (by ring)) _) _
  rw [card_product,card_product]
  refine lt_of_le_of_lt (Nat.mul_le_mul (s.names_card hΓ) (Nat.mul_le_mul hz hg)) ?_
  rw [←mul_pow,←mul_pow,←pow_add,←pow_succ']
  apply Nat.pow_lt_pow_left _ s.npos.ne'
  exact Nat.pow_lt_pow_right s.two (by have := s.lpos; omega)

theorem oracle (s : Size q k m N L u) (hΓ : Fintype.card Γ ≤ k^(k^4))
    (hK : Fintype.card K ≤ k^61) (h : D.Good L M B C) :
    ∃ P : BatchTest Γ K L, GoodTest D P := by
  let : Fintype (Dual K (Features K L)) :=
    Fintype.ofInjective (fun f => (f : Features K L → K)) DFunLike.coe_injective
  let plans := names q Γ ×ˢ strings K L N ×ˢ schedules q m L N
  let fail (p : Finset Γ × (Fin N → Fin L → K) × (Fin N → Schedule q m L))
      (c : Coins Γ K L) :=
    ∀ i, ∀ x ∈ p.1, Avoids D (p.2.2 i) (eval c x (p.2.1 i))
  have he (p) (hp : p ∈ plans) :
      #(univ.filter (fail p)) * (k^(256*L))^N ≤ Fintype.card (Coins Γ K L) := by
    obtain ⟨hi,hp⟩ := mem_product.mp hp
    obtain ⟨hz,hg⟩ := mem_product.mp hp
    exact trials h s.lpos _ (mem_filter.mp hi).2 _ (mem_filter.mp hz).2 _ (mem_filter.mp hg).2
  obtain ⟨c,hc⟩ := avoid plans fail (plans_card s hΓ hK) he
  refine ⟨eval c,fun x => affine_eval (c x),fun I hi => ?_⟩
  by_contra! hbig
  obtain ⟨z,hz,hind⟩ := extract s hK _ hbig
  choose g hg hh using fun i => (mem_filter.mp (hz i)).2
  exact hc (I,z,g) (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hind⟩,mem_filter.mpr ⟨mem_univ _,hg⟩⟩⟩) hh

end Quadratic.Counts

end
