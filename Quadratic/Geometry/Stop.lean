import Quadratic.Geometry.Recurse

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic.Stage

open Quadratic.Hamming

variable {k m h : ℕ} {F X : Type} {R : Rule k m F} {s t : Name k F} {w z P Q : Rec k m}
variable (d : Stage R h X) {r x y : X} {v u p : Child X m F} {a b : Dir X m}
variable {D : Cue X → View X k m} {J : Lift X m F → Name k F} {S : Finset (Lift X m F)}

variable [Field F] [Fintype X] (code : Rec k m ↪ F)

theorem stop_far (hh : h < k) (hp : Tail (h+1) P)
    (hv : ¬d.marked (v,r) S J P v) (hu : d.marked (v,r) S J P u)
    (hw : d.marked (v,r) S J P p) (huw : ¬Near u p) :
    d.Works code D (v,r) S J P := by
  obtain ⟨b,hb⟩ := two_centers huw (d.marked_near hu) (d.marked_near hw)
  obtain ⟨x,hx,_⟩ := hu
  obtain ⟨y,hy,_⟩ := hw
  refine ⟨⟨(u,x),(p,y),(u,x),b⟩,⟨hx,hy,hx⟩,?_,P,fun _ _ => rfl,?_⟩
  · rw [read_far _ _ huw,← hb]
    exact d.regular_other code hh _
  rintro ⟨q,z⟩ hz
  rw [read_far _ _ huw,← hb]
  by_cases hn : v = q
  · subst q
    have he : d.other v (v,z) = none := by
      by_contra ht
      obtain ⟨a,ha,_⟩ := d.side_of_other ht
      exact ha.1 rfl
    exact iff_of_false (fun h => hv ⟨_,hz,h⟩) (predict_none he)
  exact d.predict_original hh hp (fun _ _ => rfl) hn

theorem stop_line (hh : h < k) (hp : Tail (h+1) P)
    (hv : ¬d.marked (v,r) S J P v) (hu : d.marked (v,r) S J P u)
    (hw : d.marked (v,r) S J P p) (ha : Spoke a u p)
    (hf : ∀ q, d.marked (v,r) S J P q → Along a u q) :
    d.Works code D (v,r) S J P := by
  have ht := through ha (d.marked_near hu) (d.marked_near hw)
  obtain ⟨x,hx,_⟩ := hu
  obtain ⟨y,hy,_⟩ := hw
  have hc : ∃ t ∈ S, ∃ b : Bool, ∀ z ∈ S, (b = true ∧ z.1 = t.1 ↔ v = z.1) := by
    by_cases h : ∃ t ∈ S, v = t.1
    · obtain ⟨t,ht,he⟩ := h
      exact ⟨t,ht,true,fun _ _ => by simp [he,eq_comm]⟩
    exact ⟨(u,x),hx,false,fun z hz => iff_of_false (fun h => Bool.false_ne_true h.1)
      (fun he => h ⟨z,hz,he⟩)⟩
  obtain ⟨t,ht',b,hb⟩ := hc
  refine ⟨⟨(u,x),(p,y),t,b⟩,⟨hx,hy,ht'⟩,?_,P,fun _ _ => rfl,?_⟩
  · rw [read_line _ _ ha]
    exact d.regular_line code hh _ _ _
  rintro ⟨q,z⟩ hz
  rw [read_line _ _ ha]
  let off := fun w => b = true ∧ w = t.1
  have hc : off q ↔ v = q := hb _ hz
  by_cases hq : Along a u q ∧ ¬off q
  · have hs : Spoke a v q := ⟨fun h => hq.2 (hc.mpr h),ht.trans hq.1⟩
    apply seen_top hp
    · rw [d.on_edge hs]
      exact (if_pos hq).symm
    intro w h
    rw [d.on_edge hs] at h
    exact (d.copy_ht hh h).2
  exact iff_of_false (fun h => hq ⟨hf q ⟨z,hz,h⟩,fun hh => hv (by
    obtain rfl := hc.mp hh;exact ⟨z,hz,h⟩)⟩) (predict_none (if_neg hq))

theorem describes_bump (hh : h < k) (hc : Describes d D) :
    Describes (d.bump code hh) (d.read D) := by
  rintro ⟨v,r⟩ S J P hj hp ⟨⟨u,x⟩,hx,hhx⟩
  let hm := d.marked (v,r) S J P
  have hu : hm u := ⟨x,hx,hhx⟩
  by_cases hv : hm v
  · exact d.follow_center code hh hc hj hp hv
  by_cases ho : ∀ p, hm p → u = p
  · exact d.follow_copy code hh hc hj hp hu hv ho
  by_cases h : ∃ y, hm y ∧ ∃ z, hm z ∧ ¬ Near y z
  · obtain ⟨y,hy,z,hz,hn⟩ := h
    exact d.stop_far code hh hp hv hy hz hn
  have hn (y z) (hy : hm y) (hz : hm z) : Near y z := by
    by_contra he
    exact h ⟨y,hy,z,hz,he⟩
  push Not at ho
  obtain ⟨p,hp',hne⟩ := ho
  obtain ⟨a,ha⟩ := (hn _ _ hu hp').resolve_left hne
  exact d.stop_line code hh hp hv hu hp' ⟨hne,ha⟩
    (fun q hq => (through ⟨hne,ha⟩ (hn _ _ hq hu) (hn _ _ hq hp')).symm)

end Quadratic.Stage

end
