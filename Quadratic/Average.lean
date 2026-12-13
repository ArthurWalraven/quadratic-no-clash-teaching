import Quadratic.Geometry
import Quadratic.Geometry.Average

open Filter

noncomputable section

namespace Quadratic

/-- The same class supports the quadratic lower bound on all but a small
fraction of rows of every non-clashing or prediction-stable assignment. -/
theorem geometry_fraction (h : RulesGoal) : FractionGoal := by
  obtain ⟨A,_,hA⟩ := h
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hA
  have hp : (0 : ℝ) < budget A := by unfold budget; positivity
  refine ⟨1 / ((4 : ℝ) * budget A)^2,2,by positivity,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop ((max 4 n₀)^2 * budget A)] with d hd
  obtain ⟨n,hn,ha,hl,hu⟩ := select_depth A (max 4 n₀) d (by omega) hd
  obtain ⟨t,Y,hy,hsmall⟩ := Rule.fraction_bounds ((le_max_left _ _).trans hn) ha
    (hn₀ n ((le_max_right _ _).trans hn))
  exact ⟨t,depth n,Y,hl,hu,hy,hsmall,fun T _ hs => hsmall T hs.nonClashing⟩

end Quadratic

end
