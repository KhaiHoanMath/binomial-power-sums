import BinomialPowerSums.SeedDualTranslate

/-!
# Laurent expansions at every nonzero finite point

A translated rational parameter has the expected Laurent derivative.
-/

namespace BinomialPowerSums.SeedGalois

open PrimeJet
open FifthComplex (K L)
open scoped Differential RatFunc PowerSeries LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {E : Type} [Field E] [Algebra K E] [Algebra ℂ E] [Differential E]
  [IsScalarTower ℂ K E] [DifferentialAlgebra K E]
  {u : ℕ → ℂ} {n m : ℕ} (B : Frame n E)

/-- Translation of the rational parameter followed by Laurent expansion. -/
def place (c : ℂ) : K →+* L :=
  (algebraMap K L).comp (FormalLog.translation ℂ c).toRingHom

theorem place_const (c a : ℂ) : place c (algebraMap ℂ K a) = algebraMap ℂ L a := by
  change algebraMap K L (FormalLog.translation ℂ c (algebraMap ℂ K a)) = _
  rw [FormalLog.translation_coefficient,RatFunc.algebraMap_eq_C,← RatFunc.algebraMap_C]
  change ((Polynomial.C a : K) : L) = algebraMap ℂ L a
  rw [← RatFunc.coe_coe,Polynomial.coe_C,PowerSeries.coe_C]
  exact (LaurentSeries.algebraMap_apply ℂ a).symm

theorem place_poly (c : ℂ) (p : Polynomial ℂ) :
    place c (algebraMap (Polynomial ℂ) K p) = emb (Polynomial.taylor c p : ℂ⟦X⟧) := by
  change ((FormalLog.translation ℂ c (algebraMap (Polynomial ℂ) K p)) : L) = _
  rw [FormalLog.translation,IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  change (((Polynomial.taylor c p : Polynomial ℂ) : K) : L) = _
  rw [← RatFunc.coe_coe]
  rfl

local instance : Differential L := ⟨CompanionJets.laurentD⟩

theorem place_deriv (c : ℂ) (a : K) : (place c a)′ = place c a′ := by
  change CompanionJets.laurentD (algebraMap K L (FormalLog.translation ℂ c a)) =
    algebraMap K L (FormalLog.translation ℂ c a′)
  rw [FifthComplex.parameter_laurent,SeedDual.translate_parameter]

theorem laurent_constants (x : L) : x′ = 0 ↔ ∃ c : ℂ, x = algebraMap ℂ L c := by
  refine ⟨fun h => ⟨_,FormalLog.Constants.laurent_constant x h⟩,?_⟩
  rintro ⟨c,rfl⟩
  rw [← place_const 0 c,place_deriv,RatFunc.algebraMap_eq_C,← RatFunc.algebraMap_C,
    FifthComplex.parameter_polynomial,Polynomial.derivative_C,map_zero,map_zero]


end
end BinomialPowerSums.SeedGalois
