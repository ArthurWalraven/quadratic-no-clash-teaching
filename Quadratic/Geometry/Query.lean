import Quadratic.Geometry.Step

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic

open Quadratic.Hamming

variable {k m h : ℕ} {F X : Type} {R : Rule k m F} {s t : Name k F} {w z P Q : Rec k m}
variable (d : Stage R h X) {r x y : X} {v u p : Child X m F} {a b : Dir X m}

abbrev View (X : Type) (k m : ℕ) := X → Option (Rec k m)

def Suffix (h : ℕ) (P Q : Rec k m) := ∀ j : Fin k, h ≤ j.val → P j = Q j

def Tail (h : ℕ) (P : Rec k m) := ∀ j : Fin k, j.val < h → P j = none

def Through (a : X → Name k F) (d : Stage R h X) := ∀ x, Agree h (a x) (d.name x)

def Seen (R : Rule k m F) (h : ℕ) (a : X → Name k F) (P : Rec k m)
    (Z : View X k m) (x : X) :=
  ∃ w, Z x = some w ∧ R.accept (a x) (Rec.merge h w P)

def Predict (R : Rule k m F) (a : X → Name k F) (Z : View X k m) (Q : Rec k m) (x : X) :=
  ∃ w, Z x = some w ∧ R.answer Q (a x) w

theorem Suffix.mono (hp : Suffix h P Q) {i : ℕ} (hi : h ≤ i) :
    Suffix i P Q := fun j hj => hp j (hi.trans hj)

theorem Suffix.merge (hp : Suffix h P Q) (w : Rec k m) : Rec.merge h w P = Rec.merge h w Q := by
  funext i
  by_cases hi : i.val < h
  · simp [hi]
  simp [hi,hp i (by omega)]

theorem Tail.mono (hp : Tail h P) {i : ℕ} (hi : i ≤ h) :
    Tail i P := fun j hj => hp j (hj.trans_le hi)

theorem Tail.nothing (hp : Tail (h+1) P) (hh : h < k) : P ⟨h,hh⟩ = none :=
  hp _ (Nat.lt_succ_self h)

theorem Tail.data (hp : Tail (h+1) P) (hw : Rec.ht w ≤ h) :
    Rec.merge (h+1) w P = Rec.merge h w P := by
  funext i
  by_cases hi : i.val = h
  · rw [Rec.merge_apply,Rec.merge_apply,if_pos (by omega),if_neg (by omega)]
    exact (Rec.eq_none_of_ht_le hw hi.ge).trans (hp i (by omega)).symm
  by_cases hi' : i.val < h
  · simp [hi',Nat.lt_succ_of_lt hi']
  simp [hi',show ¬i.val < h+1 by omega]

theorem Seen.word {a : X → Name k F} {Z : View X k m}
    (hs : Seen R h a P Z x) : Z x ≠ none := by
  obtain ⟨w,hw,_⟩ := hs
  rw [hw];simp

theorem seen_congr {a b : X → Name k F} {U Z : View X k m}
    (he : a x = b y) (hz : U x = Z y) : Seen R h a P U x ↔ Seen R h b P Z y := by
  unfold Seen
  rw [he,hz]

theorem predict_congr {a b : X → Name k F} {U Z : View X k m}
    (he : a x = b y) (hz : U x = Z y) : Predict R a U P x ↔ Predict R b Z P y := by
  unfold Predict
  rw [he,hz]

theorem seen_top {a : X → Name k F} {U Z : View X k m} (hp : Tail h P)
    (he : U x = Z x) (hh : ∀ w, U x = some w → Rec.ht w = h) :
    Seen R h a P U x ↔ Predict R a Z P x := by
  unfold Seen Predict
  rw [← he]
  apply exists_congr
  intro w
  apply and_congr_right
  intro hw
  rw [Rule.answer,hh _ hw]
  exact ⟨fun h => ⟨fun i hi => hp _ hi.le,h⟩,fun h => h.2⟩

theorem predict_none {a : X → Name k F} {U : View X k m} (he : U x = none) :
    ¬Predict R a U P x := by simp [Predict,he]

structure Regular (h : ℕ) (a : X → Name k F) (U : View X k m) : Prop where
  bound : ∀ x w, U x = some w → Rec.ht w ≤ h
  separate : ∀ x y w z, U x = some w → U y = some z →
    Agree (max (Rec.ht w) (Rec.ht z)) (a x) (a y) → a x = a y ∧ w = z

end Quadratic

end
