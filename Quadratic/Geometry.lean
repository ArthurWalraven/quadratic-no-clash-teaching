import Quadratic.Geometry.Transfer
import Quadratic.Geometry.Scale

/-!
# Simultaneous quadratic separation from named record rules

The Hamming stages supply uniformly costly individual rows, free orbits for
non-clashing teaching, and the separated queries used by ordinary compression.
The final class has a shared Boolean cube and one private copy per cube row.
-/

open Filter

noncomputable section

namespace Quadratic

/-- The factor 87 converting a labeled menu to unordered unlabeled sites
is paid before the shared cube is added. Thus the final unlabeled cost is
exactly the VC dimension, including in the all-negative case. -/
theorem geometry (h : RulesGoal) : Goal := by
  obtain ⟨A,_,hA⟩ := h
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hA
  have hp : (0 : ℝ) < budget A := by unfold budget; positivity
  refine ⟨1 / ((4 : ℝ) * budget A)^2,2,by positivity,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop ((max 4 n₀)^2 * budget A)] with d hd
  obtain ⟨n,hn,ha,hl,hu⟩ := select_depth A (max 4 n₀) d (by omega) hd
  obtain ⟨X,_,_,_,f,hsharp,hcode⟩ := Rule.exists_core
    ((le_max_left _ _).trans hn) (hn₀ n ((le_max_right _ _).trans hn))
  obtain ⟨t,Y,hy⟩ := hsharp.pad (Nat.succ_pos _) hcode ha
  exact ⟨t,depth n + 1,Y,hl,hu,hy⟩

end Quadratic

end
