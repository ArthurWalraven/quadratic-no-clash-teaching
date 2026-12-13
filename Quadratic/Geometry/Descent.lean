import Quadratic.Geometry.Separation

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic.Stage

open Quadratic.Hamming

variable {k m h : ℕ} {F X : Type} {R : Rule k m F} {s t : Name k F} {w z P Q : Rec k m}
variable (d : Stage R h X) {r x y : X} {v u p : Child X m F} {a b : Dir X m}

def place (h : ℕ) (g : Fin m) (P : Rec k m) : Rec k m :=
  fun i => if i.val = h then some g else P i

variable {g : Fin m}

theorem tail_place (g : Fin m) (hp : Tail (h+1) P) :
    Tail h (place h g P) :=
  fun i hi => by rw [place,if_neg hi.ne];exact hp i (Nat.lt_succ_of_lt hi)

theorem place_merge (g : Fin m) (w P : Rec k m) (h : ℕ) :
    Rec.merge h w (place h g P) = Rec.merge (h+1) (Rec.snoc w h g) P := by
  funext i
  simp only [Rec.merge_apply,place,Rec.snoc_apply]
  split_ifs <;> first | rfl | omega

theorem prefix_place (g : Fin m) (P : Rec k m) (hw : Rec.ht w ≤ h) :
    Rec.truncLt (h+1) (Rec.merge h w (place h g P)) = Rec.snoc w h g := by
  funext i
  rw [place_merge,Rec.truncLt_apply,Rec.merge_apply]
  split_ifs with hi
  · rfl
  rw [Rec.snoc_apply,if_neg (by omega)]
  exact (Rec.eq_none_of_ht_le hw (by omega)).symm

theorem suffix_place (hp : Suffix h Q (place h g P)) : Suffix (h+1) Q P := by
  intro i hi
  rw [hp i (by omega),place,if_neg (by omega)]

def restrictName (J : Lift X m F → Name k F) (u : Child X m F) (x : X) := J (u,x)

variable {J : Lift X m F → Name k F}

theorem seen_data (hp : Tail (h+1) P) :
    Seen R (h+1) J P (d.next (v,r)) (v,x) ↔
      Seen R h (restrictName J v) P (d.word r) x := by
  unfold Seen
  rw [data]
  refine exists_congr fun w => and_congr_right fun hw => ?_
  rw [hp.data (d.ht hw)]
  rfl

theorem seen_copy (hh : h < k) (ha : Spoke a v u) (hj : Agree h (J (u,x)) (d.name x)) :
    Seen R (h+1) J P (d.next (v,r)) (u,x) ↔
      Seen R h (restrictName J u) (place h a.2 P) (d.word a.1) x := by
  unfold Seen
  rw [d.on_edge ha]
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨w,hw,_,rfl⟩ := d.copy_iff.mp hz
    exact ⟨w,hw,by rwa [place_merge]⟩
  rintro ⟨w,hw,he⟩
  have ht := R.trunc _ _ he (h+1)
  rw [prefix_place _ _ (d.ht hw)] at ht
  have hh' : Rec.ht (Rec.snoc w h a.2) - 1 ≤ h := by rw [Rec.ht_snoc (d.ht hw) hh];omega
  have hr := (R.localize _ _ _ (hj.mono hh')).mp ht
  exact ⟨_,d.copy_iff.mpr ⟨w,hw,hr,rfl⟩,by rwa [place_merge] at he⟩

theorem predict_graft {Z : View X k m} :
    Predict R J (d.graft v Z) P (v,x) ↔ Predict R (restrictName J v) Z P x := by
  simp [Predict,graft,restrictName]

theorem predict_sibling {Z : View X k m} (hu : v ≠ u) :
    Predict R J (d.graft v Z) P (u,x) ↔ Predict R J (d.other v) P (u,x) := by
  simp [Predict,graft,hu.symm]

theorem predict_original (hh : h < k) (hp : Tail (h+1) P) (hq : Suffix h Q P)
    (hu : v ≠ u) : Seen R (h+1) J P (d.next (v,r)) (u,x) ↔
      Predict R J (d.other v) Q (u,x) := by
  unfold Seen Predict
  rw [d.outside hu]
  refine exists_congr fun w => and_congr_right fun hw => ?_
  rw [Rule.answer,d.other_ht hh hw,(hq.mono (Nat.le_succ h)).merge]
  exact ⟨fun H => ⟨fun i hi => (hq _ (by omega)).trans (hp _ hi.le),H⟩,fun H => H.2⟩

theorem predict_erased (hh : h < k) (hq : Suffix h Q (place h g P)) :
    ¬Predict R J (d.other v) Q (u,x) := by
  rintro ⟨w,hw,hno,_⟩
  have ht := hno ⟨h,hh⟩ (d.other_ht hh hw).symm
  rw [hq _ le_rfl,place,if_pos rfl] at ht
  contradiction

variable [Field F] [Fintype X] (code : Rec k m ↪ F)

theorem restrict_through (hh : h < k) (hj : Through J (d.bump code hh)) (u : Child X m F) :
    Through (restrictName J u) d :=
  fun x => ((hj (u,x)).mono (Nat.le_succ h)).trans (d.below code _)

end Quadratic.Stage

end
