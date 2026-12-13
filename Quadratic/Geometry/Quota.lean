import Quadratic.Geometry.Step

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic.Stage

open Quadratic.Hamming

variable {k m h : ℕ} {F X : Type} {R : Rule k m F} {s t : Name k F} {w z P Q : Rec k m}
variable (d : Stage R h X) {r x y : X} {v u p : Child X m F} {a b : Dir X m}

def Full (r : X) (U : Finset X) :=
  ∀ j ≤ h+1, j ≤ #(U.filter fun x => d.depart r x < j)

theorem frequency {U : Finset X} (hf : d.Full r U) (hu : #U ≤ h+1) (a : ℕ) :
    #(U.filter fun x => h+1 - d.depart r x ≤ a) ≤ a := by
  have hh := hf (h+1-a) (Nat.sub_le _ _)
  have he := card_filter_add_card_filter_not (s := U) (fun x => d.depart r x < h+1-a)
  rw [show (U.filter fun x => ¬ d.depart r x < h+1-a) =
      (U.filter fun x => h+1 - d.depart r x ≤ a) by apply filter_congr;intros;omega] at he
  omega

def willing (r : X) (U : Finset X) :=
  U.filter fun x => d.bit r x ∧ d.depart r x ≠ 0

def tag (r x : X) := (d.name x,(d.word r x).getD Rec.emp)

theorem willing_legal {U : Finset X} (hx : x ∈ d.willing r U) :
    ∃ w, d.word r x = some w ∧ d.tag r x = (d.name x,w) ∧ w ≠ Rec.emp ∧
      Rec.ht w = d.depart r x ∧ R.accept (d.name x) w := by
  obtain ⟨_,hb,hne⟩ := mem_filter.mp hx
  obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp hb
  obtain ⟨ha,he⟩ := d.legal _ _ _ hw
  exact ⟨w,hw,by simp [tag,hw],fun h => hne (he.symm.trans (h ▸ Rec.ht_emp)),he,ha⟩

theorem quota {U : Finset X} (hf : d.Full r U) (hu : #U ≤ h+1) (a : ℕ) :
    #(((d.willing r U).image (d.tag r)).filter fun p => h+1 - Rec.ht p.2 ≤ a) ≤ a := by
  refine le_trans (card_le_card ?_) ((card_image_le (f := d.tag r)).trans (d.frequency hf hu a))
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h₁
  obtain ⟨w,_,hw,_,he,_⟩ := d.willing_legal hx
  rw [hw] at h₂
  exact mem_image_of_mem (d.tag r) (mem_filter.mpr ⟨(mem_filter.mp hx).1,by rwa [← he]⟩)

theorem extends_all {U : Finset X} (hh : h < k) (hf : d.Full r U) (hu : #U ≤ h+1) :
    ∃ g : Fin m, ∀ x ∈ U, d.copy (r,g) x ≠ none ↔ d.bit r x := by
  have h₀ (p) (hp : p ∈ (d.willing r U).image (d.tag r)) :
      R.accept p.1 p.2 ∧ p.2 ≠ Rec.emp ∧ Rec.ht p.2 ≤ h := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨w,_,hw,hn,he,ha⟩ := d.willing_legal hx
    rw [hw]
    exact ⟨ha,hn,he.le.trans (d.levels _ _)⟩
  obtain ⟨g,hg⟩ := R.extend h hh _ h₀ (d.quota hf hu)
  refine ⟨g,fun x hx => ?_⟩
  by_cases hb : d.bit r x
  · obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp hb
    have hc : R.accept (d.name x) (Rec.snoc w h g) := by
      by_cases hn : d.depart r x = 0
      · have he := (d.legal _ _ _ hw).2.trans hn
        exact R.small _ _ ((Rec.par_snoc (d.ht hw) hh).trans (Rec.ht_eq_zero.mp he))
      have ht := hg (d.tag r x) (mem_image_of_mem _ (mem_filter.mpr ⟨hx,hb,hn⟩))
      simpa only [tag,hw,Option.getD_some] using ht
    exact iff_of_true (by simp [copy,hw,hc]) hb
  have he : d.word r x = none := not_not.mp hb
  exact iff_of_false (by simp [copy,he]) hb

end Quadratic.Stage

end
