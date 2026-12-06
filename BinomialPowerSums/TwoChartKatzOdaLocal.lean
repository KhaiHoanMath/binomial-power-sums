import BinomialPowerSums.TwoChartKatzOdaOverlap
import StacksFrontier.RingTheory.DeRham.Basic
import Mathlib.Tactic.Module

/-! # The local one-form component of the Katz–Oda boundary

For a lift P of the parameter derivative, contraction of an absolute two-form
with P followed by relative projection gives its parameter coefficient.
On a relative one-form, applying this coefficient to the universal absolute
differential of its horizontal lift gives the Lie derivative. No choice of
a basis of differentials, or of commuting coordinates, enters this identity.
-/
namespace BinomialPowerSums.TwoChartKatzOda
open KaehlerDifferential RelativePeriodAlgebra ParameterCotangent KaehlerLie
open scoped KaehlerDifferential Differential ExteriorAlgebra
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
local notation "K" => RatFunc ℚ
variable {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra K A] [IsScalarTower ℚ K A]
variable (P : Lift K A)

/-- The parameter coefficient on a pair of absolute cotangent vectors. -/
private def alternatingCoefficient : Ω[A⁄ℚ] [⋀^Fin 2]→ₗ[A] Ω[A⁄K] where
  toFun v := (coordinates A P.P (v 0)).2 • (coordinates A P.P (v 1)).1 -
    (coordinates A P.P (v 1)).2 • (coordinates A P.P (v 0)).1
  map_update_add' v i a b := by
    fin_cases i <;> simp [Function.update,add_smul,smul_add] <;> abel
  map_update_smul' v i a b := by
    fin_cases i <;> simp [Function.update,smul_sub,smul_smul,mul_comm]
  map_eq_zero_of_eq' v i j h hij := by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Contraction followed by projection to a relative one-form. -/
def coefficient : (⋀[A]^2 Ω[A⁄ℚ]) →ₗ[A] Ω[A⁄K] :=
  exteriorPower.alternatingMapLinearEquiv (alternatingCoefficient P)

/-- The genuine absolute exterior differential in degree one. -/
def absoluteDerivative : Ω[A⁄ℚ] →ₗ[ℚ] (⋀[A]^2 Ω[A⁄ℚ]) :=
  (deRhamDifferential (A:=ℚ) 1).comp ((exteriorPower.oneEquiv A Ω[A⁄ℚ]).symm.toLinearMap.restrictScalars ℚ)

omit [IsScalarTower ℚ K A] in
theorem coefficient_d (c a : A) :
    coefficient P (absoluteDerivative (c • D ℚ A a)) =
      P.P c • D K A a - P.P a • D K A c := by
  let b : Fin 2 → A := Fin.cons c (fun _ => a)
  have e : (exteriorPower.oneEquiv A Ω[A⁄ℚ]).symm (D ℚ A a) =
      exteriorPower.ιMulti A 1 (fun i : Fin 1 => D ℚ A (b i.succ)) := by
    apply (exteriorPower.oneEquiv A _).injective
    rw [LinearEquiv.apply_symm_apply,exteriorPower.oneEquiv_ιMulti]
    rfl
  change coefficient P (deRhamDifferential (A:=ℚ) 1 ((exteriorPower.oneEquiv A _).symm (c • D ℚ A a))) = _
  rw [map_smul,e,show c = b 0 from rfl,deRhamDifferential_smul_ιMulti_D,coefficient,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change (coordinates A P.P (D ℚ A c)).2 • (coordinates A P.P (D ℚ A a)).1 -
    (coordinates A P.P (D ℚ A a)).2 • (coordinates A P.P (D ℚ A c)).1 = _
  rw [coordinates_D,coordinates_D]
  rfl

/-- The actual absolute differential of a local lift has Lie derivative as
its parameter coefficient, for arbitrary relative one-forms. -/
theorem coefficient_spatial (w : Ω[A⁄K]) :
    coefficient P (absoluteDerivative (spatial P w)) = P.lie w := by
  have hw : w ∈ Submodule.span A (Set.range (D K A)) := (span_range_derivation K A) ▸ Submodule.mem_top
  suffices h : ∀ c : A, coefficient P (absoluteDerivative (spatial P (c • w))) = P.lie (c • w) by
    simpa only [one_smul] using h 1
  refine Submodule.span_induction (p:=fun x _ => ∀ c : A,
    coefficient P (absoluteDerivative (spatial P (c • x))) = P.lie (c • x)) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨a,rfl⟩ c
    rw [map_smul,spatial_D,smul_sub,smul_smul,map_sub,map_sub,coefficient_d,
      dz,coefficient_d,Derivation.map_algebraMap,smul_zero,zero_sub,sub_neg_eq_add,
      P.onBase,rationalParameter_X,map_one,one_smul,Derivation.leibniz,Lift.lie_smul,Lift.lie_D]
    abel
  · intro c
    simp
  · intro v w _ _ hv hw c
    simp only [smul_add,map_add,hv c,hw c]
  · intro a v _ h c
    simpa only [smul_smul] using h (c*a)

end
end BinomialPowerSums.TwoChartKatzOda
