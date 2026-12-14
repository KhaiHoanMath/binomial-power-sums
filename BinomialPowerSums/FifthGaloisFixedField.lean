import BinomialPowerSums.FifthSolutionRingComparison
import BinomialPowerSums.FifthSolutionAutomorphisms
import BinomialPowerSums.DifferentialGaloisFixedField
import BinomialPowerSums.DifferentialSolutionRingSimple

/-!
# The actual fifth-power solution field is a Picard--Vessiot field

The generated fundamental solution ring is differentially simple, its
fraction field is the previously constructed origin extension, and the
common fixed field of all actual differential automorphisms is `ℂ(z)`.
These properties are derived from the certified fundamental system and
constant-field computation.
-/

namespace BinomialPowerSums.FifthSolutionField

open RelativePeriodAlgebra FifthComplex DifferentialMatrix FifthSolutionRingComparison
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] baseAlgebra differential differentialAlgebra constantAlgebra constantTower
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 2000

local instance fixedFieldOriginFractionAlgebra :
    Algebra OriginRing (FractionRing OriginRing) := OreLocalization.instAlgebra
local instance fixedFieldParameterFractionAlgebra : Algebra K (FractionRing OriginRing) :=
  OreLocalization.instAlgebra (R₀ := K) (R := OriginRing)

/-- The actual origin extension is the fraction field of its fundamental
solution ring. -/
theorem originFractionRing : IsFractionRing OriginRing Extension := by
  let e : FractionRing OriginRing ≃ₐ[OriginRing] Extension :=
    { originFractionEquiv.toRingEquiv with
      commutes' := fun a => originFractionMap_algebraMap a }
  exact IsFractionRing.of_algEquiv e

attribute [local instance] originFractionRing

/-- The fixed field of the complete actual differential automorphism
group is exactly the rational-function parameter field. -/
theorem fixed_element_mem_base (x : Extension)
    (hx : ∀ σ : Automorphism, σ.val x = x) :
    ∃ a : K, algebraMap K Extension a = x := by
  exact DifferentialMatrix.fixed_element_mem_base
    (fun a ha => (constants a).mp ha)
    (fun c => (constants _).mpr ⟨c,rfl⟩)
    systemMatrix originUnit origin_equation x (fun σ hσ => hx ⟨σ,hσ⟩)

/-- Equality of the common fixed field, stated pointwise in both directions. -/
theorem fixed_iff_mem_base (x : Extension) :
    (∀ σ : Automorphism, σ.val x = x) ↔ ∃ a : K, algebraMap K Extension a = x := by
  constructor
  · exact fixed_element_mem_base x
  · rintro ⟨a,rfl⟩ σ
    exact σ.val.commutes a

/-- Differential simplicity is proved for the generated ring itself. -/
theorem origin_solutionRing_simple :
    letI := ringDifferential systemMatrix originUnit origin_equation
    ∀ I : Ideal OriginRing, DifferentialIdeal.Stable I → I = ⊥ ∨ I = ⊤ :=
  solutionRing_differential_simple
    (fun a ha => (constants a).mp ha)
    (fun c => (constants _).mpr ⟨c,rfl⟩)
    systemMatrix originUnit origin_equation

end
end BinomialPowerSums.FifthSolutionField
