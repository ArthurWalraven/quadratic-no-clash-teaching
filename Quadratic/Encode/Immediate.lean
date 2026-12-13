import Quadratic.Law.Raw
import OrdinaryRecords.Rectangle
import OrdinaryRecords.Parallel

open Finset Filter NQT ShortRecords ShortRecords.Sample
open scoped Classical

noncomputable section

namespace Quadratic.Encode

variable {q m n M L B C : ℕ} {F K I X : Type} [NeZero q] [NeZero m]
    (D : Domain X I) (P : X → Word q m) (w : I → Word q m)

omit [NeZero m] in
theorem later_code : Code D (Predict fun x i => decide (later (P x) (tip (w i)))) q := by
  refine Code.weaken (Code.chain D (fun i => home (w i)) (fun i => (tip (w i)).val) _ ?_)
    (Fintype.card_fin q).le
  rintro x i j he ht ⟨a,ha,hj,hs⟩
  exact ⟨a,ha.trans he.symm,lt_of_le_of_lt (Fin.le_iff_val_le_val.mpr ht) hj,hs⟩

omit [NeZero m] in
theorem near_code : Code D (Predict fun x i => decide (near (P x) (tip (w i)))) q := by
  refine Code.weaken (Code.chain D (fun i => home (w i)) (fun i => (tip (w i)).val) _ ?_)
    (Fintype.card_fin q).le
  rintro x i j he ht ⟨a,ha,hj,hs⟩
  exact ⟨a,ha.trans he.symm,(Fin.le_iff_val_le_val.mpr ht).trans hj,hs⟩

variable [Field K] [Fintype K] [Fintype I] {A : Tests n q m L M F K}

theorem hit_code (hb : 0 < B) (hd : A.D.Good L M B C) (key : I → K) :
    Code D (Predict fun x i =>
      decide (A.D.hit (home (w i)) (lastData (P x) (home (w i))).2 (key i))) (q*(B+1)) := by
  let R (b : Fin q) (_ : Unit) (g : Fin m) :=
    univ.filter (fun i => A.D.hit b g (key i))
  have h (b) : Packet (fun p : Unit × Fin m => fun i => decide (i ∈ R b p.1 p.2))
      (B+1) (B+1) := by
    refine Ordinary.rectangle_packet hb le_rfl key (fun _ _ _ h => (mem_filter.mp h).2)
      (fun _ _ _ => Or.inl Subset.rfl) ?_ (hd.rectangle b)
    intro i j he
    left
    intro t g hi
    exact mem_filter.mpr ⟨mem_univ _,he ▸ (mem_filter.mp hi).2⟩
  have hc := Code.all D (fun i => home (w i)) _
    (fun x b => ((),(lastData (P x) b).2)) h
  rw [Fintype.card_fin] at hc
  apply hc.relax
  intro x S _ y hy i hi
  exact (hy i hi).trans (decide_eq_decide.mpr (by simp [R]))

def immediateCost (B q : ℕ) := join (q*(B+1)) (join (q*(B+1)) (q*(B+1)))

variable [Zero F] (s : I → Tags q F)

theorem immediate_code (hb : 0 < B) (hd : A.D.Good L M B C) :
    Code D (Predict fun x i => decide (A.immediate (s i) (w i) (P x))) (immediateCost B q) := by
  have hp := hit_code D P w hb hd (fun i => A.pieceColor (s i) (w i) (tip (w i)))
  have hw := hit_code D P w hb hd (fun i => A.windowColor (s i) (w i) (tip (w i)))
  have ht := hit_code D P w hb hd (fun i => A.batchColor (s i) (w i) (home (w i)))
  apply (hp.pair (hw.pair ht)).predict
  intro y x S z U i _ hx _ hz hi hj
  apply decide_eq_decide.mpr
  exact and_congr (not_congr (decide_eq_decide.mp ((hx.1 i hi).symm.trans (hz.1 i hj))))
    (and_congr (not_congr (decide_eq_decide.mp ((hx.2.1 i hi).symm.trans (hz.2.1 i hj))))
      (imp_congr_right fun _ =>
        not_congr (decide_eq_decide.mp ((hx.2.2 i hi).symm.trans (hz.2.2 i hj)))))

end Quadratic.Encode

end
