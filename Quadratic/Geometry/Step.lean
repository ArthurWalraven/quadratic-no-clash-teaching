import Quadratic.Geometry.Bump

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic.Stage

open Quadratic.Hamming

variable {k m h : ℕ} {F X : Type} {R : Rule k m F} {s t : Name k F} {w z P Q : Rec k m}
variable (d : Stage R h X) {r x y : X} {v u p : Child X m F} {a b : Dir X m}
variable [Field F] [Fintype X] (code : Rec k m ↪ F)

theorem next_unique (hh : h < k)
    (hx : d.next (v,r) (u,x) = some w) (hy : d.next (v,r) (p,y) = some z)
    (he : d.nextName code (u,x) = d.nextName code (p,y)) : w = z := by
  have he' : d.name x = d.name y :=
    d.name_snd code (s := (u,x)) (t := (p,y)) (fun _ _ => congrFun he _)
  have hp := (d.name_fst code hh he).1
  by_cases hu : v = u
  · subst u
    by_cases hw : v = p
    · subst p
      rw [data] at hx hy
      exact d.unique _ _ _ _ _ hx hy he'
    obtain ⟨_,ha,_⟩ := d.side_of_next hw (by rw [hy];simp)
    exact (ha.amount hp).elim
  obtain ⟨_,ha,_⟩ := d.side_of_next hu (by rw [hx];simp)
  have hw : v ≠ p := fun h => ha.amount ((congrArg amount h).trans hp.symm)
  rw [d.outside hu] at hx
  rw [d.outside hw] at hy
  exact d.unique_other code hh hx hy he

theorem next_legal (hh : h < k) (hx : d.next (v,r) (u,x) = some w) :
    R.accept (d.nextName code (u,x)) w ∧ Rec.ht w = d.nextDepart (v,r) (u,x) := by
  have ht : R.accept (d.name x) w ∧ Rec.ht w = d.nextDepart (v,r) (u,x) := by
    by_cases hu : v = u
    · subst u
      rw [data] at hx
      simpa [nextDepart] using d.legal _ _ _ hx
    obtain ⟨a,ha,_⟩ := d.side_of_next hu (by rw [hx];simp)
    rw [d.on_edge ha] at hx
    simpa [nextDepart,hu] using d.copy_ht hh hx
  have hb : Rec.ht w - 1 ≤ h := by
    rw [ht.2,nextDepart]
    split_ifs
    · exact (Nat.sub_le _ _).trans (d.levels _ _)
    omega
  exact ⟨(R.localize _ _ _ ((d.below code _).mono hb)).mpr ht.1,ht.2⟩

def bump (hh : h < k) : Stage R (h+1) (Lift X m F) where
  name := d.nextName code
  word := d.next
  depart := d.nextDepart
  levels := by
    intro r z
    unfold nextDepart
    split_ifs
    · exact (d.levels _ _).trans (Nat.le_succ h)
    exact le_rfl
  legal := by
    rintro ⟨v,r⟩ ⟨u,x⟩ w hx
    exact d.next_legal code hh hx
  fixed := d.fixed_name code
  unique := by
    rintro ⟨v,r⟩ ⟨u,x⟩ ⟨p,y⟩ w z hx hy he
    exact d.next_unique code hh hx hy he
  seed := by
    rintro ⟨v,r⟩
    obtain ⟨x,hx⟩ := d.seed r
    exact ⟨(v,x),by rw [data,hx]⟩

def base (R : Rule k m F) : Stage R 0 F where
  name := fun _ _ => (0,0)
  word r x := if r = x then some Rec.emp else none
  depart _ _ := 0
  levels _ _ := le_rfl
  legal := by
    intro r x w hw
    split_ifs at hw
    · obtain rfl := Option.some.inj hw
      exact ⟨R.small _ _ Rec.par_emp,Rec.ht_emp⟩
  fixed _ _ _ := rfl
  unique := by
    intro r x y w z hw hz _
    split_ifs at hw hz
    exact (Option.some.inj hw).symm.trans (Option.some.inj hz)
  seed := fun r => ⟨r,if_pos rfl⟩

theorem base_bit (R : Rule k m F) (u v : F) : (base R).bit u v ↔ u = v := by
  simp [bit,base]

end Quadratic.Stage

end
