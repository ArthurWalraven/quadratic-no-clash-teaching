import Quadratic.Geometry.Slope

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic

open Quadratic.Hamming

variable {k m h : ℕ} {F X : Type} {R : Rule k m F} {s t : Name k F} {w z P Q : Rec k m}

theorem Agree.mono (hst : Agree h s t) {i : ℕ} (hi : i ≤ h) :
    Agree i s t := fun j hj => hst j (hj.trans_le hi)

theorem Agree.symm (hst : Agree h s t) : Agree h t s := fun i hi => (hst i hi).symm

theorem Agree.trans {u : Name k F} (hst : Agree h s t) (htu : Agree h t u) :
    Agree h s u := fun i hi => (hst i hi).trans (htu _ hi)

abbrev Dir (X : Type) (m : ℕ) := X × Fin m
abbrev Child (X : Type) (m : ℕ) (F : Type) := Dir X m → F
abbrev Lift (X : Type) (m : ℕ) (F : Type) := Child X m F × X
abbrev Move (k m : ℕ) := Option (Fin k × Fin m)

structure Stage (R : Rule k m F) (h : ℕ) (X : Type) where
  name : X → Name k F
  word : X → X → Option (Rec k m)
  depart : X → X → ℕ
  levels : ∀ r x, depart r x ≤ h
  legal : ∀ r x w, word r x = some w → R.accept (name x) w ∧ Rec.ht w = depart r x
  fixed : ∀ x y, Agree h (name x) (name y) → name x = name y
  unique : ∀ r x y w z, word r x = some w → word r y = some z → name x = name y → w = z
  seed : ∀ r, ∃ x, word r x = some Rec.emp

namespace Stage

variable (d : Stage R h X) {r x y : X}

theorem ht (hw : d.word r x = some w) : Rec.ht w ≤ h :=
  (d.legal _ _ _ hw).2.le.trans (d.levels _ _)

def bit (r x : X) := d.word r x ≠ none

def lookup (r : X) (s : Name k F) :=
  if he : ∃ w, ∃ x, d.word r x = some w ∧ d.name x = s then he.choose else Rec.emp

theorem lookup_eq (hw : d.word r x = some w) : d.lookup r (d.name x) = w := by
  have he : ∃ z, ∃ y, d.word r y = some z ∧ d.name y = d.name x := ⟨w,x,hw,rfl⟩
  rw [lookup,dif_pos he]
  obtain ⟨y,hy,h⟩ := he.choose_spec
  exact d.unique _ _ _ _ _ hy hw h

def copy (a : Dir X m) (x : X) : Option (Rec k m) :=
  (d.word a.1 x).bind fun w =>
    if R.accept (d.name x) (Rec.snoc w h a.2) then some (Rec.snoc w h a.2) else none

theorem copy_iff {a : Dir X m} :
    d.copy a x = some z ↔ ∃ w, d.word a.1 x = some w ∧
      R.accept (d.name x) (Rec.snoc w h a.2) ∧ Rec.snoc w h a.2 = z := by
  unfold copy
  cases d.word a.1 x with
  | none => simp
  | some w =>
    by_cases hw : R.accept (d.name x) (Rec.snoc w h a.2) <;> simp [hw]

theorem copy_seed (hh : h < k) (a : Dir X m) :
    ∃ x, d.copy a x ≠ none := by
  obtain ⟨x,hx⟩ := d.seed a.1
  have he : R.accept (d.name x) (Rec.snoc Rec.emp h a.2) :=
    R.small _ _ (Rec.par_snoc (d.ht hx) hh)
  exact ⟨x,by rw [copy,hx];simp [he]⟩

theorem copy_ht {a : Dir X m} (hh : h < k) (hc : d.copy a x = some z) :
    R.accept (d.name x) z ∧ Rec.ht z = h+1 := by
  obtain ⟨w,hw,ha,rfl⟩ := d.copy_iff.mp hc
  exact ⟨ha,Rec.ht_snoc (d.ht hw) hh⟩

theorem copy_unique {a : Dir X m} (hx : d.copy a x = some w) (hy : d.copy a y = some z)
    (he : d.name x = d.name y) : w = z := by
  obtain ⟨u,hu,_,rfl⟩ := d.copy_iff.mp hx
  obtain ⟨v,hv,_,rfl⟩ := d.copy_iff.mp hy
  rw [d.unique _ _ _ _ _ hu hv he]

end Stage

end Quadratic

end
