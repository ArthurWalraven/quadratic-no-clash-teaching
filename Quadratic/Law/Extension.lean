import Quadratic.Law.Tests

open Finset Filter NQT ShortRecords
open scoped Classical

noncomputable section

namespace Quadratic.Tests

variable {q m n M L : ℕ} {F K : Type} [Zero F] [Zero K] [NeZero q] [NeZero m]
    (A : Tests n q m L M F K)

def request (x : Tags q F × Word q m) : Finset K :=
  let i := tip x.2
  {A.pieceColor x.1 x.2 i, A.windowColor x.1 x.2 i, A.batchColor x.1 x.2 (block i)}

theorem request_size (x) : #(A.request x) ≤ 3 := by
  dsimp only [request]
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  exact (card_insert_le _ _).trans (by simp)

variable (quota : ∀ (b : Fin q) (S : Finset K), #S ≤ 3*q →
    ∃ g : Fin m, ∀ x ∈ S, ¬ A.D.hit b g x)

include quota in
theorem extend (h : ℕ) (hh : h < levels q) (S : Finset (Tags q F × Word q m))
    (hs : ∀ x ∈ S, A.Accept x.1 x.2 ∧ x.2 ≠ Rec.emp ∧ Rec.ht x.2 ≤ h)
    (hg : ∀ a : ℕ, #(S.filter fun x => h+1 - Rec.ht x.2 ≤ a) ≤ a) :
    ∃ g : Fin m, ∀ x ∈ S, A.Accept x.1 (Rec.snoc x.2 h g) := by
  let j : Step q := ⟨h,hh⟩
  let W := S.filter fun x => h+1 - Rec.ht x.2 ≤ q
  have hw : #(W.biUnion A.request) ≤ 3*q := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul W _ 3 (fun x _ => A.request_size x)).trans ?_)
    rw [smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (hg q)
  obtain ⟨g,hg⟩ := quota (block j) _ hw
  refine ⟨g,?_⟩
  rintro ⟨s,w⟩ hx i a ha g' hg'
  obtain ⟨hp,_,ht⟩ := hs (s,w) hx
  have hm := Rec.lt_ht ha.2.1
  rw [Rec.ht_snoc ht hh] at hm
  have he (c : Step q) (hc : c < j) : w c = Rec.snoc w h g c := by
    simp [show c.val ≠ h from (show c.val < h from hc).ne]
  rcases lt_or_eq_of_le (show a ≤ j by change a.val ≤ h; omega) with ht'|ht'
  · exact A.inherits hp ha (fun _ _ => rfl) (fun c hc => he c (hc.trans_lt ht')) hg'
  subst a
  have hh' : Rec.snoc w h g j = some g := by simp [j]
  obtain rfl := Option.some.inj (hg'.symm.trans hh')
  have hi := adj_last ha (fun c hc => (he c hc).symm) ht
  have hv : (s,w) ∈ W := by
    apply mem_filter.mpr
    refine ⟨hx,?_⟩
    change h+1 - Rec.ht w ≤ q
    rw [← hi,Nat.add_sub_add_right]
    exact block_gap ha.2.2.1
  have hall (x) (hx : x ∈ A.request (s,w)) : ¬ A.D.hit (block i) g' x := by
    rw [ha.2.2.1]
    exact hg _ (mem_biUnion.mpr ⟨_,hv,hx⟩)
  apply (A.pass_eq (s := s) (t := s) (i := i) (fun _ _ => rfl)
    (fun c hc => he c (hc.trans_lt ha.2.2.2.1))).mp
  dsimp only [request] at hall
  rw [tip_eq hi] at hall
  exact ⟨hall _ (mem_insert_self _ _),hall _ (mem_insert_of_mem (mem_insert_self _ _)),
    fun _ => hall _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))⟩

def rule : Rule (levels q) m F where
  accept := A.Accept
  small := fun s _ => A.small s
  trunc := fun _ _ => A.trunc
  localize := fun _ _ _ => A.localize
  extend := A.extend quota

end Quadratic.Tests

end
