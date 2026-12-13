import Quadratic.Geometry.Descent

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic

open Quadratic.Hamming

variable {k m h : ℕ} {F X : Type} {R : Rule k m F} {s t : Name k F} {w z P Q : Rec k m}
variable (d : Stage R h X) {r x y : X} {v u p : Child X m F} {a b : Dir X m}

structure Cue (X : Type) where
  first : X
  second : X
  third : X
  flag : Bool

def Cue.In (c : Cue X) (S : Finset X) := c.first ∈ S ∧ c.second ∈ S ∧ c.third ∈ S

def Describes (d : Stage R h X) (D : Cue X → View X k m) :=
  ∀ (r : X) (S : Finset X) (J : X → Name k F) (P : Rec k m), Through J d → Tail h P →
    (∃ x ∈ S, Seen R h J P (d.word r) x) →
    ∃ c : Cue X, c.In S ∧ Regular h d.name (D c) ∧ ∃ Q : Rec k m, Suffix h Q P ∧
      ∀ x ∈ S, Seen R h J P (d.word r) x ↔ Predict R J (D c) Q x

namespace Stage

variable {D : Cue X → View X k m}

def read (D : Cue X → View X k m) (c : Cue (Lift X m F)) : View (Lift X m F) k m :=
  if c.first.1 = c.second.1 then
    d.graft c.first.1 (D ⟨c.first.2,c.second.2,c.third.2,c.flag⟩)
  else match side c.first.1 c.second.1 with
    | none => d.other (corner c.first.1 c.second.1 c.flag)
    | some a => d.onLine c.first.1 a (fun x => c.flag = true ∧ x = c.third.1)

theorem read_one (c : Cue X) (u : Child X m F) :
    d.read D ⟨(u,c.first),(u,c.second),(u,c.third),c.flag⟩ = d.graft u (D c) := by
  simp [read]

theorem read_far {z : Lift X m F} (b : Bool) (hw : ¬Near v u) :
    d.read D ⟨(v,x),(u,y),z,b⟩ = d.other (corner v u b) := by
  have hn : v ≠ u := fun h => hw (.inl h)
  have he : side v u = none := by
    refine Option.eq_none_iff_forall_not_mem.mpr ?_
    intro i hi
    exact hw (side_iff.mp hi).near
  simp [read,hn,he]

theorem read_line {z : Lift X m F} (b : Bool) (hw : Spoke a v u) :
    d.read D ⟨(v,x),(u,y),z,b⟩ =
      d.onLine v a (fun w => b = true ∧ w = z.1) := by
  simp [read,hw.1,side_iff.mpr hw]

def initial [Field F] (R : Rule k m F) (c : Cue F) := (base R).word c.first

theorem describes_base [Field F] (R : Rule k m F) : Describes (base R) (initial R) := by
  intro r S J P _ hp h
  obtain ⟨x,hx,h⟩ := h
  obtain rfl := (base_bit R r x).mp h.word
  refine ⟨⟨r,r,r,false⟩,⟨hx,hx,hx⟩,?_,P,fun _ _ => rfl,?_⟩
  · refine ⟨fun _ _ he => (base R).ht he,?_⟩
    intro x y w z hw hz _
    exact ⟨rfl,(base R).unique r x y _ _ hw hz rfl⟩
  intro x _
  exact seen_top hp rfl (fun _ hw => ((base R).legal _ _ _ hw).2)

end Stage

end Quadratic

end
