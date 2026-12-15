import BinomialPowerSums.JetProductNormal
import BinomialPowerSums.JetProductNormalRestriction

/-!
# The product criterion for a finite family of fundamental systems

For Picard–Vessiot factors in a common extension with unchanged
constants the restriction and extension hypotheses hold automatically.
-/

namespace BinomialPowerSums.JetProduct

open Set SeedGalois CompanionJets
open FifthComplex (K L)
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 10000

variable {E : Type} [Field E] [Algebra K E] [Differential E]

variable [DifferentialAlgebra K E]
  {I : Type} [Finite I] {F : I → IntermediateField K E}

local notation "M" => join F univ

theorem PV.independentActions {α : Type} [LinearOrder α]
    (hf : ∀ i, PV (F i))
    (hc : ∀ x : E, x′ = 0 → ∃ c : ℂ, x = algebraMap K E (algebraMap ℂ K c))
    (w : I → α) (hw : Function.Injective w)
    (hv : ∀ i, ∃ (g : M ≃ₐ[K] M) (σ : F i ≃ₐ[K] F i),
      Compatible (M) g ∧ (∀ x, g (inc F i x) = inc F i (σ x)) ∧
      (∀ j, w j < w i → ∀ x, g (inc F j x) = inc F j x) ∧ Generates (F i) σ) :
    IndependentActions F := by
  have hm := PV.join hf
  have hr (i : I) := (hf i).restriction hm hc (le_join (mem_univ i))
  exact independentActions_of_loops F w hw (fun i => (hf i).stable) hm.stable
    (fun g hg i => (hr i).1 g hg) (fun i => (hr i).2) hv

end
end BinomialPowerSums.JetProduct
