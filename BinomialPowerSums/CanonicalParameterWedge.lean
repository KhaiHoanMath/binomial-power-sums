import BinomialPowerSums.TwoChartKatzOdaLocal
import Mathlib.LinearAlgebra.Alternating.Curry

/-! # Wedging relative one-forms with the base differential

The map d t ∧ (−) from relative one-forms to absolute two-forms exists on
any algebra over ℚ(t), including rings with no chosen parameter lift. The
derivation a ↦ d t ∧ d a annihilates ℚ(t), giving the map by the universal
property of relative Kähler differentials. Where a parameter lift exists,
contraction of this canonical wedge is a left inverse.
-/
namespace BinomialPowerSums.TwoChartKatzOda
open KaehlerDifferential RelativePeriodAlgebra ParameterCotangent KaehlerLie
open scoped KaehlerDifferential Differential ExteriorAlgebra
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
local notation "K" => RatFunc ℚ
variable {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra K A] [IsScalarTower ℚ K A]

/-- Left exterior multiplication in degree one. -/
def leftWedge {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (u : M) :
    M →ₗ[R] (⋀[R]^2 M) :=
  (exteriorPower.alternatingMapLinearEquiv ((exteriorPower.ιMulti R 2).curryLeft u)).comp
    (exteriorPower.oneEquiv R M).symm.toLinearMap

theorem leftWedge_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (u v : M) :
    leftWedge (R:=R) u v = exteriorPower.ιMulti R 2 (Matrix.vecCons u (fun _ => v)) := by
  have e : (exteriorPower.oneEquiv R M).symm v = exteriorPower.ιMulti R 1 (fun _ => v) := by
    apply (exteriorPower.oneEquiv R M).injective
    rw [LinearEquiv.apply_symm_apply,exteriorPower.oneEquiv_ιMulti]
  rw [leftWedge,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,e,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem leftWedge_self {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (u : M) :
    leftWedge (R:=R) u u=0 := by
  rw [leftWedge_apply]
  exact (exteriorPower.ιMulti R 2).map_eq_zero_of_eq _ (i:=0) (j:=1) rfl (by decide)

private def absoluteWedgeD : Derivation ℚ A (⋀[A]^2 Ω[A⁄ℚ]) :=
  (leftWedge (R:=A) (dz A)).compDer (D ℚ A)

private theorem absoluteWedgeD_scalar (c : K) : absoluteWedgeD (algebraMap K A c)=0 := by
  change leftWedge (R:=A) (dz A) (D ℚ A (algebraMap K A c))=0
  rw [absoluteD_scalar,map_smul,leftWedge_self,smul_zero]

private def relativeWedgeD : Derivation K A (⋀[A]^2 Ω[A⁄ℚ]) where
  toLinearMap :=
    { toFun := absoluteWedgeD
      map_add' := map_add _
      map_smul' := fun c a => by
        change absoluteWedgeD (c • a)=c • absoluteWedgeD a
        rw [Algebra.smul_def,Derivation.leibniz,absoluteWedgeD_scalar,smul_zero,add_zero,algebraMap_smul] }
  map_one_eq_zero' := absoluteWedgeD.map_one_eq_zero
  leibniz' := absoluteWedgeD.leibniz

/-- The parameter wedge requires no derivation lifting d/dt on the ring. -/
def canonicalWedge : Ω[A⁄K] →ₗ[A] (⋀[A]^2 Ω[A⁄ℚ]) :=
  relativeWedgeD.liftKaehlerDifferential

theorem canonicalWedge_D (a : A) : canonicalWedge (D K A a)=leftWedge (R:=A) (dz A) (D ℚ A a) :=
  Derivation.liftKaehlerDifferential_comp_D _ _

/-- Evaluation on the relative differential of a function recovers its
class after wedging with dt and contracting with the parameter vector field. -/
theorem coefficient_canonicalWedge (P : Lift K A) (v : Ω[A⁄K]) :
    coefficient P (canonicalWedge v) = v := by
  have h : (coefficient P).comp canonicalWedge = LinearMap.id := by
    apply Derivation.liftKaehlerDifferential_unique
    ext a
    change coefficient P (canonicalWedge (D K A a)) = D K A a
    rw [canonicalWedge_D,leftWedge_apply,coefficient,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    change (coordinates A P.P (dz A)).2 • (coordinates A P.P (D ℚ A a)).1 -
      (coordinates A P.P (D ℚ A a)).2 • (coordinates A P.P (dz A)).1 = _
    rw [coordinates_dz A P.P P.onBase,coordinates_D]
    simp
  exact LinearMap.congr_fun h v

theorem canonicalWedge_injective (P : Lift K A) : Function.Injective (canonicalWedge (A:=A)) :=
  fun _ _ he => by simpa only [coefficient_canonicalWedge] using congrArg (coefficient P) he

end
end BinomialPowerSums.TwoChartKatzOda
