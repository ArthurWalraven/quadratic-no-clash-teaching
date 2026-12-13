import Quadratic.Geometry.Stage

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic.Stage

open Quadratic.Hamming

variable {k m h : ℕ} {F X : Type} {R : Rule k m F} {s t : Name k F} {w z P Q : Rec k m}
variable (d : Stage R h X) {r x y : X} {v u p : Child X m F} {a b : Dir X m}

def other (v : Child X m F) (z : Lift X m F) :=
  (side v z.1).bind fun a => d.copy a z.2

def next (r z : Lift X m F) :=
  if r.1 = z.1 then d.word r.2 z.2 else d.other r.1 z

@[simp] theorem data (v : Child X m F) (x y : X) : d.next (v,y) (v,x) = d.word y x := by
  simp [next]

theorem outside (hu : v ≠ u) (y x : X) :
    d.next (v,y) (u,x) = d.other v (u,x) := if_neg hu

theorem on_edge (hu : Spoke a v u) (y x : X) :
    d.next (v,y) (u,x) = d.copy a x := by
  rw [d.outside hu.1,other]
  simp [side_iff.mpr hu]

theorem side_of_other {z : Lift X m F} (h : d.other v z ≠ none) :
    ∃ a, Spoke a v z.1 ∧ d.copy a z.2 ≠ none := by
  unfold other at h
  cases hs : side v z.1 with
  | none => exact (h (by rw [hs];rfl)).elim
  | some a => exact ⟨a,side_iff.mp hs,by rw [hs] at h;exact h⟩

theorem side_of_next (hn : v ≠ u) (hx : d.next (v,r) (u,x) ≠ none) :
    ∃ a, Spoke a v u ∧ d.copy a x ≠ none :=
  d.side_of_other (by rw [d.outside hn] at hx; exact hx)

theorem near_of_next (hx : d.next (v,r) (u,x) ≠ none) : Near v u := by
  by_cases hn : v = u
  · exact .inl hn
  obtain ⟨a,ha,_⟩ := d.side_of_next hn hx
  exact ha.near

def nextDepart (r z : Lift X m F) :=
  if r.1 = z.1 then d.depart r.2 z.2 else h+1

variable [Field F] [Fintype X] (code : Rec k m ↪ F)

def coeff (x : X) (a : Dir X m) :=
  code (Rec.snoc (d.lookup a.1 (d.name x)) h a.2)

def nextName (z : Lift X m F) : Name k F :=
  fun i => if i.val = h then (amount z.1,weighted (d.coeff code z.2) z.1) else d.name z.2 i

theorem below (x : Lift X m F) :
    Agree h (d.nextName code x) (d.name x.2) :=
  fun _ hi => if_neg hi.ne

theorem name_fst (hh : h < k)
    (he : d.nextName code (u,x) = d.nextName code (v,y)) :
    amount u = amount v ∧ weighted (d.coeff code x) u = weighted (d.coeff code y) v := by
  simpa [nextName] using congrFun he ⟨h,hh⟩

theorem name_snd {s t : Lift X m F} (he : Agree (h+1) (d.nextName code s) (d.nextName code t)) :
    d.name s.2 = d.name t.2 :=
  d.fixed _ _ ((d.below code s).symm.trans
    ((he.mono (Nat.le_succ _)).trans (d.below code t)))

theorem fixed_name (s t : Lift X m F)
    (he : Agree (h+1) (d.nextName code s) (d.nextName code t)) :
    d.nextName code s = d.nextName code t := by
  funext i
  by_cases hi : i.val = h
  · exact he _ (Nat.lt_succ_iff.mpr hi.le)
  rw [nextName,nextName,if_neg hi,if_neg hi,d.name_snd code he]

omit [Field F] [Fintype X] in
theorem copied (hc : d.copy a x = some w) : d.coeff code x a = code w := by
  obtain ⟨z,hz,_,rfl⟩ := d.copy_iff.mp hc
  rw [coeff,d.lookup_eq hz]

theorem unique_other (hh : h < k)
    (hx : d.other v (u,x) = some w) (hy : d.other v (p,y) = some z)
    (he : d.nextName code (u,x) = d.nextName code (p,y)) : w = z := by
  obtain ⟨a,ha,_⟩ := d.side_of_other (hx ▸ by simp : d.other v (u,x) ≠ none)
  obtain ⟨b,hb,_⟩ := d.side_of_other (hy ▸ by simp : d.other v (p,y) ≠ none)
  have he' : d.name x = d.name y := d.name_snd code (s := (u,x)) (t := (p,y)) (fun _ _ => congrFun he _)
  have hp := d.name_fst code hh he
  have hc : d.coeff code x = d.coeff code y := by unfold coeff;rw [he']
  rw [← hc] at hp
  have hf := same_weight ha hb (d.coeff code x) hp.1 hp.2
  rw [other,side_iff.mpr ha] at hx
  rw [other,side_iff.mpr hb] at hy
  rw [d.copied code hx,hc,d.copied code hy] at hf
  exact code.injective hf

end Quadratic.Stage

end
