import Quadratic.Geometry.Fraction

open Finset GraphTeaching.Samples

namespace Quadratic

variable {n d r k : ℕ} {C : Finset (Finset (Fin n))} {Aux : Type*}
    (encode : Finset (Fin n × Bool) → Finset (Fin n × Bool) × Aux)
    (decode : Finset (Fin n × Bool) → Aux → Fin n → Bool)
    (retain : ∀ x ∈ C, (encode (full x)).1 ⊆ full x)
    (correct : ∀ x ∈ C, ∀ i, decode (encode (full x)).1 (encode (full x)).2 i = decide (i ∈ x))
    (stable : ∀ x ∈ C, ∀ S, (encode (full x)).1 ⊆ S → S ⊆ full x →
      decode (encode S).1 (encode S).2 =
        decode (encode (full x)).1 (encode (full x)).2)

include retain correct stable

/-- Only prediction stability on intermediate restrictions is needed.
The encoder and auxiliary message may both change under deletion. -/
theorem stable_reduction :
    ∃ (T : C → Finset (Fin n)) (out : Finset (Fin n) → Finset (Fin n) → Finset (Fin n)),
      MutualTests.StableOnFull T out ∧ ∀ x, #(T x) = #(encode (full x.val)).1 := by
  let tests (x : C) := (encode (full x.val)).1.image Prod.fst
  let read (S V : Finset (Fin n)) := S.image fun i => (i,decide (i ∈ V))
  let out (S V : Finset (Fin n)) := univ.filter fun i =>
    decode (encode (read S V)).1 (encode (read S V)).2 i = true
  refine ⟨tests,out,?_,?_⟩
  · intro x S ht
    let R := read S (x.val ∩ S)
    have hl : (encode (full x.val)).1 ⊆ R := by
      rintro ⟨i,b⟩ hb
      have hi : i ∈ S := ht (mem_image_of_mem Prod.fst hb)
      have he := mem_full.mp (retain x.val x.property hb)
      exact mem_image.mpr ⟨i,hi,by simp [hi,he]⟩
    have hu : R ⊆ full x.val := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact mem_full.mpr (by simp [hi])
    have he := stable x.val x.property R hl hu
    ext i
    exact (mem_filter.trans (and_iff_right (mem_univ _))).trans (by
      rw [he,correct x.val x.property,decide_eq_true_eq])
  intro x
  apply card_image_iff.mpr
  rintro ⟨i,b⟩ hb ⟨j,c⟩ hc (he : i = j)
  subst j
  exact Prod.ext rfl ((mem_full.mp (retain _ x.property hb)).symm.trans
    (mem_full.mp (retain _ x.property hc)))

/-- Even an arbitrary auxiliary message cannot save retained examples
under prediction stability. Accuracy is only required on complete rows. -/
theorem Bounds.stable_auxiliary (h : Bounds C d r) :
    ∃ x ∈ C, r ≤ #(encode (full x)).1 := by
  obtain ⟨T,out,hs,hc⟩ := stable_reduction encode decode retain correct stable
  obtain ⟨x,hx⟩ := h.stable T out hs
  exact ⟨x.val,x.property,hx.trans_eq (hc x)⟩

/-- Exact cardinalities are preserved by forgetting the labels in each
retained subgraph, so the same fraction and mean bounds apply. -/
theorem fraction_auxiliary
    (h : ∀ (T : C → Finset (Fin n)) (out : Finset (Fin n) → Finset (Fin n) → Finset (Fin n)),
      MutualTests.StableOnFull T out → Fraction C k T) :
    #{x : C | #(encode (full x.val)).1 < k+1} * 2^(k^2) ≤ #C * (k*k^10+1) ∧
    #C * (k+1) * (2^(k^2) - (k*k^10+1)) ≤
      (∑ x : C, #(encode (full x.val)).1) * 2^(k^2) := by
  obtain ⟨T,out,hs,hc⟩ := stable_reduction encode decode retain correct stable
  simpa only [Fraction,hc] using h T out hs

end Quadratic
