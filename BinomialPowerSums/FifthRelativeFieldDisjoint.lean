import BinomialPowerSums.FifthRelativeFullImage
import BinomialPowerSums.FixedFieldLinearDisjoint

/-!
# Linear disjointness of the actual fifth and lower solution fields

The full relative symplectic image gives compatible lifts of every
actual fifth-field automorphism fixing the complete lower solution
factor. The certified common fixed field is the rational parameter
field, so the two entire solution fields are linearly disjoint.
-/

namespace BinomialPowerSums.FifthRelativeFullImage

open FifthSolutionField
noncomputable section
attribute [local instance] FifthSolutionField.baseAlgebra
attribute [local instance] FifthJointSolutionField.baseAlgebra FifthJointSolutionField.baseTower
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 2000

/-- Linear disjointness of the entire lower companion solution field
and the entire actual fifth Picard--Vessiot field over `ℂ(z)`. -/
theorem lowerField_linearlyDisjoint :
    FifthJointSolutionField.lowerField.LinearDisjoint FifthSolutionField.Extension := by
  apply FixedFieldLinearDisjoint.linearDisjoint_of_lifts (fun σ : Automorphism => σ.val)
  · intro a ha
    obtain ⟨c,hc⟩ := fixed_element_mem_base a ha
    exact ⟨c,hc.symm⟩
  · intro σ
    obtain ⟨τ,hτ,hfix⟩ := lift_fifth_fixing_lower σ
    exact ⟨τ,hτ.compatible,hfix⟩

end
end BinomialPowerSums.FifthRelativeFullImage
