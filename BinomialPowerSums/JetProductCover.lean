import BinomialPowerSums.JetProductTransport
import BinomialPowerSums.JetExtensionPull

/-!
# Both signs in the same logarithmic solution field

The factors below are the actual homogeneous fields of the seed
equations, with the ordinary ones embedded on the common quadratic
cover. The substitution takes the original logarithm to twice the
logarithm of the new variable.
-/

namespace BinomialPowerSums.JetProduct

open SeedGalois CompanionJets FifthComplex SeedJordan
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter signedAlgebra signedDifferential
  signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 12000

local instance coverCharL : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance coverDiffL : Differential L := ⟨laurentD⟩

def includeSeries : L →ₐ[K] E :=
  { signedLaurent.toRingHom with commutes' := fun _ => rfl }

section
attribute [-instance] signedModule signedSMul signedAlgebra signedDifferential
  signedDifferentialAlgebra signedTower
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance origDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

variable {U : Type} [Field U] [Algebra K U] (ψ : E →+* U)
    (hc : ∀ a, ψ (algebraMap K E a) = algebraMap K U a)

def transported (s : ℕ) : IntermediateField K U :=
  (ordinaryFrame (s+3) (by omega)).field.map
    ({ψ with commutes' := hc} : E →ₐ[K] U)

theorem ordinary_data [Differential U]
    (hd : ∀ x, (ψ x)′ = ψ x′) (ι : L →ₐ[K] U)
    (hi : ∀ x, ψ (QuarticJet.Frobenius.coefficient x) = ι x)
    (s : ℕ) (hg : (Label.ordinary s).classicalImage) :
    LocalData (.ordinary s) ι (transported ψ hc s) := by
  let φ : L →ₐ[K] E :=
    { QuarticJet.Frobenius.coefficient with commutes' := fun _ => rfl }
  let θ : E →ₐ[K] U := {ψ with commutes' := hc}
  have h := of_frame (.ordinary s) (ordinary_galois (s+3) (by omega)) rfl
    φ (fun a => FormalLog.derivative_coefficient L QuarticJet.x⁻¹ a) hg
  have he : θ.comp φ = ι := AlgHom.ext hi
  have h' := h.map θ hd
  rw [he] at h'
  exact h'

end

def factor : Label → IntermediateField K E
  | .ordinary s => transported JetExtension.pull
      (fun a => JetExtension.pull_coefficient (algebraMap K L a)) s
  | .alternating s => (alternatingFrame (s+3) (by omega)).field

theorem local_data (f : Label) (hc : f.classicalImage) : LocalData f includeSeries (factor f) := by
  cases f with
  | ordinary s =>
    exact ordinary_data JetExtension.pull (fun a => JetExtension.pull_coefficient
      (algebraMap K L a)) JetExtension.pull_deriv includeSeries JetExtension.pull_coefficient s hc
  | alternating s =>
    exact of_frame (.alternating s) (alternating_galois (s+3) (by omega)) rfl
      includeSeries signedLaurent_derivative hc

end
end BinomialPowerSums.JetProduct
