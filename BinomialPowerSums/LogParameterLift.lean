import BinomialPowerSums.ParameterContraction
import BinomialPowerSums.DivisorialChartLattice
import BinomialPowerSums.DivisorialAdapted

/-! # Parameter derivations on adapted charts

The coefficient derivation extends uniquely through the étale coordinate
map and the subsequent localization. It fixes every normal equation,
so its interior multiplication on absolute forms preserves every weight.
-/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open KaehlerDifferential LogBoundary RelativePeriodAlgebra ParameterCotangent
open scoped ExteriorAlgebra
attribute [local instance 2000] Ring.toIntAlgebra
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {A S I : Type} [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  {d : ℕ} (x : Fin d → A)
  (he : @Algebra.FormallyEtale _ _ _ _ (MvPolynomial.aeval (R:=K) x).toRingHom.toAlgebra)

include he in
theorem chart_parameter_lift :
    ∃ P : Derivation ℤ A A,
      (∀ c : K, P (algebraMap K A c) = algebraMap K A (rationalParameter.deriv c)) ∧
      ∀ i, P (x i) = 0 := by
  let : Differential K := rationalParameter
  let B := MvPolynomial (Fin d) K
  let : Algebra B A := (MvPolynomial.aeval (R:=K) x).toRingHom.toAlgebra
  have : IsScalarTower K B A := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap K A c = (MvPolynomial.aeval x) (algebraMap K (MvPolynomial (Fin d) K) c)
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  have : Algebra.FormallyEtale B A := he
  let P := coefficientDerivative (σ:=Fin d) («K»:=K)
  refine ⟨liftEtale A P, ?_, ?_⟩
  · intro c
    rw [IsScalarTower.algebraMap_apply K B A, liftEtale_algebraMap,
      IsScalarTower.algebraMap_apply K B A]
    exact congrArg (algebraMap B A) (coefficientDerivative_C c)
  · intro i
    have h : algebraMap B A (MvPolynomial.X i) = x i := MvPolynomial.aeval_X x i
    rw [← h, liftEtale_algebraMap, show P (MvPolynomial.X i) = 0 from coefficientDerivative_X i,
      map_zero]

variable [Algebra ℚ S] [Algebra A S] [IsScalarTower K A S]
  (ν : I → Fin d) (ids : List I) (all : ∀ i, i ∈ ids)
  [IsLocalization.Away (ids.map (x ∘ ν)).prod S]

include he in
theorem tangent_parameter_lift :
    ∃ P : Derivation ℤ S S,
      (∀ c : K, P (algebraMap K S c) = algebraMap K S (rationalParameter.deriv c)) ∧
      TangentToBoundary (A:=A) (parameterQ S P) (componentUnit (S:=S) (x ∘ ν) ids all) := by
  obtain ⟨D,hD,hx⟩ := chart_parameter_lift x he
  let : Algebra.FormallyEtale A S :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (ids.map (x ∘ ν)).prod)
  refine ⟨liftEtale S D, ?_, ⟨?_, ?_⟩⟩
  · intro c
    simp only [IsScalarTower.algebraMap_apply K A S, liftEtale_algebraMap, hD]
  · intro a
    exact ⟨D a, (liftEtale_algebraMap S D a).symm⟩
  · intro i
    refine ⟨0, ?_⟩
    change liftEtale S D _ = _
    rw [componentUnit_val, liftEtale_algebraMap, Function.comp_apply, hx, map_zero, zero_mul]

end
end BinomialPowerSums.DivisorialLog
