import Quadratic.OffsetProof.Packet

/-!
# A linear packet for all affine singleton tests in a window
-/

open Finset ShortRecords.Sample
open scoped Classical

namespace Quadratic

theorem offsets : OffsetsGoal := by
  intro B C _
  refine ⟨21*B + 9*C,?_⟩
  intro q k m L M K _ _ D hD T ht g J hj I _ b e f
  let Q : OffsetProof.Problem q k m L I K := ⟨D,T,g,J,b,e,f⟩
  have h := Q.code (B := B) (C := C)
    (fun R hr => hD.sparse T ht g R ((card_le_card hr).trans hj)) hj
  obtain ⟨menu,hs,hm⟩ := h
  exact ⟨menu,hs,fun x S => hm x S trivial⟩

end Quadratic
