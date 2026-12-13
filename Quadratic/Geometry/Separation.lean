import Quadratic.Geometry.Query

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic.Stage

open Quadratic.Hamming

variable {k m h : ℕ} {F X : Type} {R : Rule k m F} {s t : Name k F} {w z P Q : Rec k m}
variable (d : Stage R h X) {r x y : X} {v u p : Child X m F} {a b : Dir X m}

def graft (v : Child X m F) (Z : View X k m) : View (Lift X m F) k m :=
  fun x => if x.1 = v then Z x.2 else d.other v x

def onLine (u : Child X m F) (a : Dir X m) (off : Child X m F → Prop) :
    View (Lift X m F) k m :=
  fun x => if Along a u x.1 ∧ ¬off x.1 then d.copy a x.2 else none

theorem onLine_copy {off : Child X m F → Prop} {z : Lift X m F}
    (hw : d.onLine u a off z = some w) : d.copy a z.2 = some w := by
  unfold onLine at hw
  split_ifs at hw
  exact hw

theorem other_eq {z : Lift X m F} (hw : d.other v z = some w) :
    ∃ a, Spoke a v z.1 ∧ d.copy a z.2 = some w := by
  obtain ⟨a,ha,_⟩ := d.side_of_other (show d.other v z ≠ none by rw [hw];simp)
  exact ⟨a,ha,by rw [other,side_iff.mpr ha] at hw;exact hw⟩

theorem other_ht (hh : h < k) {z : Lift X m F} (hw : d.other v z = some w) :
    Rec.ht w = h+1 := by
  obtain ⟨_,_,hc⟩ := d.other_eq hw
  exact (d.copy_ht hh hc).2

variable [Field F] [Fintype X] (code : Rec k m ↪ F)

theorem name_upper {s t : Lift X m F} (hs : s.1 = t.1) (he : d.name s.2 = d.name t.2) :
    d.nextName code s = d.nextName code t := by
  unfold nextName coeff
  rw [hs,he]

theorem regular_other (hh : h < k) (v : Child X m F) :
    Regular (h+1) (d.nextName code) (d.other v) := by
  refine ⟨fun _ _ h => (d.other_ht hh h).le,?_⟩
  rintro ⟨u,x⟩ ⟨p,y⟩ w z hw hz he
  rw [d.other_ht hh hw,d.other_ht hh hz,max_self] at he
  have hn := d.fixed_name code _ _ he
  exact ⟨hn,d.unique_other code hh hw hz hn⟩

theorem regular_line (hh : h < k) (u : Child X m F) (a : Dir X m)
    (off : Child X m F → Prop) :
    Regular (h+1) (d.nextName code) (d.onLine u a off) := by
  have ht (x w) (hx : d.onLine u a off x = some w) : Rec.ht w = h+1 :=
    (d.copy_ht hh (d.onLine_copy hx)).2
  refine ⟨fun x w hx => (ht x w hx).le,?_⟩
  intro x y w z hw hz he
  rw [ht _ _ hw,ht _ _ hz,max_self] at he
  exact ⟨d.fixed_name code _ _ he,
    d.copy_unique (d.onLine_copy hw) (d.onLine_copy hz) (d.name_snd code he)⟩

theorem regular_graft (hh : h < k) (v : Child X m F) {Z : View X k m}
    (hr : Regular h d.name Z) :
    Regular (h+1) (d.nextName code) (d.graft v Z) := by
  refine ⟨?_,?_⟩
  · intro x w hx
    unfold graft at hx
    split_ifs at hx
    · exact (hr.bound _ _ hx).trans (Nat.le_succ _)
    exact (d.other_ht hh hx).le
  rintro ⟨u,x⟩ ⟨p,y⟩ w z hw hz he
  simp only [graft] at hw hz
  split_ifs at hw hz with h₁ h₂ h₃
  · subst u p
    have hc := max_le (hr.bound _ _ hw) (hr.bound _ _ hz)
    have h₀ := hr.separate x y _ _ hw hz (((d.below code (v,x)).mono hc).symm.trans
      (he.trans ((d.below code (v,y)).mono hc)))
    exact ⟨d.name_upper code rfl h₀.1,h₀.2⟩
  · obtain ⟨_,ha,_⟩ := d.other_eq hz
    rw [d.other_ht hh hz,max_eq_right ((hr.bound _ _ hw).trans (Nat.le_succ h))] at he
    have hp := (d.name_fst code hh (d.fixed_name code _ _ he)).1
    exact (ha.amount (h₁ ▸ hp)).elim
  · obtain ⟨_,ha,_⟩ := d.other_eq hw
    rw [d.other_ht hh hw,max_eq_left ((hr.bound _ _ hz).trans (Nat.le_succ h))] at he
    have hp := (d.name_fst code hh (d.fixed_name code _ _ he)).1
    exact (ha.amount (h₃ ▸ hp.symm)).elim
  exact (d.regular_other code hh v).separate _ _ _ _ hw hz he

end Quadratic.Stage

end
