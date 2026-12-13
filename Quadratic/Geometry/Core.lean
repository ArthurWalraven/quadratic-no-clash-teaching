import Quadratic.Geometry.Menu
import Quadratic.Geometry.Stop
import Quadratic.Geometry.Collision

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic

open MutualTests (Menu Unlabeled)

variable {k m h A : ℕ} {F X : Type} {R : Rule k m F}

theorem Stage.bit_iff (d : Stage R h X) (r x : X) :
    d.bit r x ↔ Seen R h d.name Rec.emp (d.word r) x := by
  refine ⟨fun hb => ?_,Seen.word⟩
  obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp hb
  exact ⟨w,hw,by rw [Rec.merge_emp_of_ht_le (d.ht hw)]; exact (d.legal _ _ _ hw).1⟩

theorem Describes.menu [Fintype F] [Fintype X] [DecidableEq X] {d : Stage R h X}
    {D : Cue X → View X k m} (hd : Describes d D) (hs : R.Short A) :
    Menu (family d.bit) (A+3) (4 * (A+3) + 1 + A + 1) := by
  have hh (c : Cue X) : ∃ decode : Finset X → Finset (X → Bool),
      (∀ U, #(decode U) ≤ 2 ^ A) ∧ (Regular h d.name (D c) →
      ∀ (Q : Rec k m) (S : Finset X), ∃ U ⊆ S, #U ≤ A ∧ ∃ y ∈ decode U,
        ∀ x ∈ S, y x = decide (Predict R d.name (D c) Q x)) := by
    by_cases hr : Regular h d.name (D c)
    · obtain ⟨decode,hc,he⟩ := hr.packet hs
      exact ⟨decode,hc,fun _ => he⟩
    exact ⟨fun _ => ∅,fun _ => Nat.zero_le _,fun he => (hr he).elim⟩
  choose decode hc he using hh
  apply Cue.select decode hc
  intro r S hpos
  obtain ⟨i,hi,hb⟩ := hpos
  obtain ⟨c,hs,hr,Q,_,hf⟩ := hd r S d.name Rec.emp (fun _ _ _ => rfl) (fun _ _ => rfl)
    ⟨i,hi,(d.bit_iff r i).mp hb⟩
  obtain ⟨V,hv,hcard,y,hy,ha⟩ := he c hr Q S
  refine ⟨c,hs,V,hv,hcard,y,hy,fun x hx => ?_⟩
  rw [ha x hx,decide_eq_true_eq,d.bit_iff,hf x hx]

variable [Field F] [Fintype F] [NeZero m]

theorem stages (R : Rule k m F) (code : Rec k m ↪ F) (h : ℕ) (hh : h ≤ k) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (d : Stage R h X)
      (D : Cue X → View X k m) (A : Turns k m F X),
      d.Positive ∧ d.Forcing A ∧ Describes d D := by
  induction h with
  | zero =>
    exact ⟨F,inferInstance,inferInstance,Stage.base R,Stage.initial R,Turns.base k m F,
      Stage.positive_base,Stage.forcing_base,Stage.describes_base R⟩
  | succ h ih =>
    obtain ⟨X,_,_,d,D,A,hp,ha,hc⟩ := ih (Nat.le_of_succ_le hh)
    let _ := A.nontrivial
    exact ⟨Lift X m F,inferInstance,inferInstance,d.bump code hh,d.read D,A.bump h,
      d.positive_bump code hh hp,d.forcing_bump A code hh ha,d.describes_bump code hh hc⟩

def cost (A : ℕ) := 87 * (A + 3 + (4 * (A + 3) + 1 + A + 1))

theorem Rule.core (hs : R.Short A) (code : Rec k m ↪ F)
    (hl : k*m+1 < Fintype.card F) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Nonempty X) (f : X → X → Prop),
      Sharp f (k+1) ∧ Unlabeled (family f) (cost A) := by
  obtain ⟨X,_,_,d,D,A',hp,ha,hd⟩ := stages R code k le_rfl
  exact ⟨X,inferInstance,inferInstance,inferInstance,d.bit,
    Stage.sharp hp ha hl,(hd.menu hs).unlabeled⟩

end Quadratic

end
