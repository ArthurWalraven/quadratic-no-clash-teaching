import Quadratic.Geometry.Query

open Finset Filter NQT
open scoped Classical

noncomputable section

namespace Quadratic

open ShortRecords (Packet)

namespace Partial

variable {X I Θ : Type}

def keys (v : X → Option I) (S : Finset X) : Finset I :=
  S.biUnion fun x => (v x).toFinset

theorem mem_keys {v : X → Option I} {S : Finset X} {i : I} :
    i ∈ keys v S ↔ ∃ x ∈ S, v x = some i := by
  simp [keys,Option.mem_def]

theorem representatives {v : X → Option I} {S : Finset X} {H : Finset I}
    (hs : H ⊆ keys v S) : ∃ U ⊆ S, #U ≤ #H ∧ keys v U = H := by
  induction H using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,le_rfl,by simp [keys]⟩
  | @insert i H hi ih =>
    obtain ⟨x,hx,hv⟩ := mem_keys.mp (hs (mem_insert_self _ _))
    obtain ⟨U,hu,hc,he⟩ := ih (fun _ hw => hs (mem_insert_of_mem hw))
    refine ⟨insert x U,insert_subset_iff.mpr ⟨hx,hu⟩,?_,?_⟩
    · rw [card_insert_of_notMem hi]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right hc _)
    · rw [← he]
      ext j
      simp [keys,hv]

def read (v : X → Option I) (y : I → Bool) (x : X) := (v x).elim false y

theorem pull {A b : ℕ} {f : Θ → I → Bool} (h : Packet f A b) (v : X → Option I) :
    Packet (fun θ => read v (f θ)) A b := by
  obtain ⟨D,hc,hD⟩ := h
  refine ⟨fun U => (D (keys v U)).image (read v),
    fun _ => card_image_le.trans (hc _),?_⟩
  intro θ S
  obtain ⟨H,hh,hc,y,hy,he⟩ := hD θ (keys v S)
  obtain ⟨U,hu,hl,hk⟩ := representatives hh
  refine ⟨U,hu,hl.trans hc,read v y,mem_image.mpr ⟨y,by rwa [hk],rfl⟩,?_⟩
  intro x hx
  change read v y x = read v (f θ) x
  unfold read
  cases h : v x with
  | none => rfl
  | some i => exact he i (mem_keys.mpr ⟨x,hx,h⟩)

end Partial

variable {k m h A : ℕ} {F X : Type} {R : Rule k m F}
  {a : X → Name k F} {Z : View X k m}

abbrev Key (a : X → Name k F) (Z : View X k m) :=
  {p : Name k F × Rec k m // ∃ x, a x = p.1 ∧ Z x = some p.2}

def key (a : X → Name k F) (Z : View X k m) (x : X) : Option (Key a Z) :=
  if b : (Z x).isSome then some ⟨(a x,(Z x).get b),x,rfl,(Option.some_get b).symm⟩ else none

theorem Regular.separated (hr : Regular h a Z) (p q : Key a Z)
    (hag : Agree (max (Rec.ht p.val.2) (Rec.ht q.val.2)) p.val.1 q.val.1) : p = q := by
  obtain ⟨x,hx,hw⟩ := p.property
  obtain ⟨y,hy,hz⟩ := q.property
  rw [← hx,← hy] at hag
  obtain ⟨he,hf⟩ := hr.separate x y _ _ hw hz hag
  exact Subtype.ext (Prod.ext (hx.symm.trans (he.trans hy)) hf)

theorem Regular.packet [Fintype F] (hr : Regular h a Z) (hs : R.Short A) :
    Packet (fun (Q : Rec k m) x => decide (Predict R a Z Q x)) A A := by
  have hp := Partial.pull (hs (Key a Z) (fun p => p.val.1) (fun p => p.val.2)
    hr.separated) (key a Z)
  convert hp using 1
  funext Q x
  cases he : Z x with
  | none => simp [Partial.read,key,he,Predict]
  | some w => simp [Partial.read,key,he,Predict]

end Quadratic

end
