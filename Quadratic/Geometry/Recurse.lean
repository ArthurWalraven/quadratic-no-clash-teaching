import Quadratic.Geometry.Atlas
import Quadratic.Geometry.Deficit

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic.Stage

open Quadratic.Hamming

variable {k m h : ℕ} {F X : Type} {R : Rule k m F} {s t : Name k F} {w z P Q : Rec k m}
variable (d : Stage R h X) {r x y : X} {v u p : Child X m F} {a b : Dir X m}
variable {D : Cue X → View X k m} {J : Lift X m F → Name k F} {S : Finset (Lift X m F)}

def marked (r : Lift X m F) (S : Finset (Lift X m F))
    (J : Lift X m F → Name k F) (P : Rec k m) (u : Child X m F) :=
  ∃ x, (u,x) ∈ S ∧ Seen R (h+1) J P (d.next r) (u,x)

theorem marked_near (hm : d.marked (v,r) S J P u) : Near v u := by
  obtain ⟨_,_,h⟩ := hm
  exact d.near_of_next h.word

variable [Field F] [Fintype X] (code : Rec k m ↪ F)

def Works (D : Cue X → View X k m) (r : Lift X m F) (S : Finset (Lift X m F))
    (J : Lift X m F → Name k F) (P : Rec k m) :=
  ∃ c : Cue (Lift X m F), c.In S ∧ Regular (h+1) (d.nextName code) (d.read D c) ∧
    ∃ Q : Rec k m, Suffix (h+1) Q P ∧ ∀ x ∈ S,
      Seen R (h+1) J P (d.next r) x ↔ Predict R J (d.read D c) Q x

theorem follow (hh : h < k) (hc : Describes d D)
    (hj : Through J (d.bump code hh)) (hu : d.marked (v,r) S J P u) (y : X) (W : Rec k m)
    (ht : Tail h W)
    (hm : ∀ x, Seen R (h+1) J P (d.next (v,r)) (u,x) ↔
      Seen R h (restrictName J u) W (d.word y) x)
    (hs : ∀ Q : Rec k m, Suffix h Q W → Suffix (h+1) Q P)
    (he : ∀ Q : Rec k m, Suffix h Q W → ∀ p x, u ≠ p → (p,x) ∈ S →
      (Seen R (h+1) J P (d.next (v,r)) (p,x) ↔ Predict R J (d.other u) Q (p,x))) :
    d.Works code D (v,r) S J P := by
  obtain ⟨z,hz,hz'⟩ := hu
  obtain ⟨c,⟨h₁,h₂,h₃⟩,hr,Q,hq,hw⟩ := hc y (slice u S) (restrictName J u) W
    (d.restrict_through code hh hj u) ht ⟨z,mem_slice.mpr hz,(hm z).mp hz'⟩
  refine ⟨⟨(u,c.first),(u,c.second),(u,c.third),c.flag⟩,
    ⟨mem_slice.mp h₁,mem_slice.mp h₂,mem_slice.mp h₃⟩,?_,Q,hs _ hq,?_⟩
  · rw [read_one]
    exact d.regular_graft code hh _ hr
  rintro ⟨p,x⟩ hx
  rw [read_one]
  by_cases hu : u = p
  · subst p
    rw [d.predict_graft,hm]
    exact hw x (mem_slice.mpr hx)
  rw [d.predict_sibling hu]
  exact he _ hq _ _ hu hx

theorem follow_center (hh : h < k) (hc : Describes d D)
    (hj : Through J (d.bump code hh)) (hp : Tail (h+1) P)
    (hu : d.marked (v,r) S J P v) :
    d.Works code D (v,r) S J P :=
  d.follow code hh hc hj hu r P (hp.mono (Nat.le_succ h)) (fun _ => d.seen_data hp)
    (fun _ hq => hq.mono (Nat.le_succ h))
    (fun _ hq _ _ hv _ => d.predict_original hh hp hq hv)

theorem follow_copy (hh : h < k) (hc : Describes d D)
    (hj : Through J (d.bump code hh)) (hp : Tail (h+1) P)
    (hu : d.marked (v,r) S J P u) (hv : ¬d.marked (v,r) S J P v)
    (ho : ∀ p, d.marked (v,r) S J P p → u = p) :
    d.Works code D (v,r) S J P := by
  have hn : v ≠ u := fun h => hv (h ▸ hu)
  obtain ⟨a,ha⟩ := (d.marked_near hu).resolve_left hn
  refine d.follow code hh hc hj hu a.1 (place h a.2 P) (tail_place _ hp)
    (fun x => d.seen_copy hh ⟨hn,ha⟩ (d.restrict_through code hh hj u x))
    (fun _ hq => suffix_place hq) ?_
  intro Q hq p x hne hx
  exact iff_of_false (fun hs => hne (ho p ⟨x,hx,hs⟩)) (d.predict_erased hh hq)

end Quadratic.Stage

end
