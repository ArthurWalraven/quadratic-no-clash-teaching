import Quadratic.Construction
import Quadratic.MaskProof
import Quadratic.OffsetProof

namespace Quadratic

/-- At height n⁴ the record rule has a universal O(n²) packet bound,
including retained query locations and auxiliary bits. -/
theorem rules : RulesGoal := rules_of masks offsets

end Quadratic
