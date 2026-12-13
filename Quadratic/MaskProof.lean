import Quadratic.MaskProof.Draw

/-!
# Simultaneous masks for the quadratic record rules
-/

open Filter

namespace Quadratic

theorem masks : MasksGoal := by
  refine ⟨1000,1000000,by decide,?_⟩
  filter_upwards [MaskProof.scales] with n hn
  obtain ⟨K,hK,iK,h⟩ := hn
  obtain ⟨D,hD,_⟩ := h.draw
  exact ⟨K,hK,iK,h.high,D,hD⟩

end Quadratic
