import Quadratic.Rules
import Quadratic.Average
import Quadratic.Consequences

/-!
# Quadratic teaching cost and exact ordinary unlabeled compression

`Quadratic.Goal` wraps the simultaneous conclusion in `Quadratic.Bounds`.
`Checks/Quadratic.lean` restates the conclusion directly on binary data.
-/

namespace Quadratic

/-- For every sufficiently large exact VC dimension d, one finite binary
class has common individual, recursive and no-clash teaching cost Θ(d²),
stable compression cost at least that large, and ordinary unlabeled
compression cost exactly d. -/
theorem main : Goal := geometry rules

/-- The same conclusions hold with a uniform bound on the fraction of
short rows and the mean cost under any non-clashing or stable assignment. -/
theorem fraction : FractionGoal := geometry_fraction rules

end Quadratic

#print axioms Quadratic.masks
#print axioms Quadratic.offsets
#print axioms Quadratic.Counts.pressure
#print axioms Quadratic.Counts.oracle
#print axioms Quadratic.Anchored.profile_cover
#print axioms Quadratic.Tests.probe
#print axioms Quadratic.Encode.short
#print axioms Quadratic.rules
#print axioms Quadratic.Turns.collision
#print axioms Quadratic.Rule.core
#print axioms Quadratic.Copies.ordinary
#print axioms Quadratic.Sharp.pad
#print axioms Quadratic.stable_reduction
#print axioms Quadratic.Bounds.stable_auxiliary
#print axioms Quadratic.fraction_auxiliary
#print axioms Quadratic.geometry
#print axioms Quadratic.Mobile.count
#print axioms Quadratic.fraction
#print axioms Quadratic.main
