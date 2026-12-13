import Quadratic.Geometry.Dimension
import Quadratic.Geometry.PrivateCode

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic

open MutualTests (nctd Unlabeled teaching_assignment)
open GraphTeaching

variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [DecidableEq Y]
  {f : X → Y → Prop} {d r A : ℕ}

theorem Sharp.standardBounds (h : Sharp f r) (hv : d ≤ (family f).vcDim)
    (hu : Unlabeled (family f) d) {n : ℕ} (e : Y ≃ Fin n) :
    Bounds (NQT.relabel e (family f)) d r := by
  let C := NQT.relabel e (family f)
  have hn : C.Nonempty :=
    ⟨_,map_mem_relabel.mpr (row_mem f (Classical.arbitrary X))⟩
  have hh : Unlabeled C d := hu.transport e
  have hvc : C.vcDim = d :=
    le_antisymm (unlabeled_lower hh.scheme) (hv.trans (vcDim_relabel _ _).ge)
  have ht (x : Finset (Fin n)) (hx : x ∈ C) : teachingDim C x = r :=
    (h.relabel e x hx).1
  have hnc : nctd C = r := le_antisymm (Nat.sInf_le (teaching_assignment ht))
    (h.lower.trans (nctd_relabel_lower _ _))
  obtain ⟨ht',hr,hd⟩ := uniform_dimensions hn ht
  refine ⟨hn,hvc,hnc,ht',hr,hd,h.relabel e,
    hnc.ge.trans (Samples.nctd_le_ssc _),?_,labeled_without_bits hh,hh.scheme,
    fun _ _ hb => hvc.ge.trans (labeled_lower hb),fun _ hb => hvc.ge.trans (unlabeled_lower hb),
    fun _ _ => multiplicity (fun x hx => (ht x hx).ge),?_⟩
  · intro T out hs
    obtain ⟨x,hx⟩ := stable_cost hn hs
    exact ⟨x,hnc.ge.trans hx⟩
  intro S hs
  exact missing_pattern (by rw [hvc,hs];exact Nat.lt_succ_self _)

theorem Sharp.to_fin (h : Sharp f r) (hv : d ≤ (family f).vcDim)
    (hu : Unlabeled (family f) d) :
    ∃ (n : ℕ) (C : Finset (Finset (Fin n))), Bounds C d r :=
  ⟨_,_,h.standardBounds hv hu (Fintype.equivFin Y)⟩

/-- The shared Boolean cube fixes the dimension. The private copy
identified by a positive observation carries the entire teaching lower bound. -/
theorem Sharp.pad (h : Sharp f r) (hr : 0 < r) (hu : Unlabeled (family f) A)
    (ha : A + 1 ≤ d) : ∃ (n : ℕ) (C : Finset (Finset (Fin n))), Bounds C d r :=
  (Copies.sharp d hr h).to_fin (Copies.shatter d f) (Copies.ordinary hu ha)

end Quadratic

end
