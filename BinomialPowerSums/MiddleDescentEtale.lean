import BinomialPowerSums.EtaleCurveDeRham
import BinomialPowerSums.MiddleConstituentAffine

/-! # The parameter lift on an étale coordinate chart

In the coordinate x the relative form a dx has absolute spatial
lift a dx. Its differential is ∂a dz ∧ dx. We prove this on the
ring of global sections of the actual affine scheme.
-/
namespace BinomialPowerSums.MiddleDescent.Etale
open CategoryTheory AlgebraicGeometry ParameterCotangent UniversalExterior
open RelativePeriodAlgebra VectorSheafScalars PeriodSubquotient Opposite
open TopologicalSpace AffineRegular KaehlerDifferential EtaleCurveDeRham
open scoped ExteriorAlgebra
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] AffineKatzOda.rationalTower
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

variable (A : Type) [CommRing A] [Algebra K A] [Algebra (Polynomial K) A]
    [IsScalarTower K (Polynomial K) A] [Algebra.FormallyEtale (Polynomial K) A]
abbrev T := PrimeSpectrum.Top A
abbrev S := Sections (⊤ : Opens (T A))
@[instance_reducible] def algRat : Algebra ℚ (S A) := ((algebraMap K (S A)).comp (algebraMap ℚ K)).toAlgebra
omit [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A] [Algebra.FormallyEtale (Polynomial K) A] in
theorem tower : IsScalarTower K A (S A) := IsScalarTower.of_algebraMap_eq fun _ => rfl
attribute [local instance] algRat tower

abbrev α := IsScalarTower.toAlgHom K A (S A)
abbrev P := param K A
abbrev Ptop := sectionDerivation (P A) (⊤ : Opens (T A))
abbrev ξ := α A (x K A)
abbrev raw (a : A) := α A a • exactWedge K (fun _ : Fin 1 => ξ A)

theorem d_fiber (a : A) : D K A a = fiber K A a • D K A (x K A) := by
  apply (formEquiv K A).injective
  rw [map_smul,formEquiv_D,formEquiv_D,fiber_x,smul_eq_mul,mul_one]

theorem d_top (a : A) :
    D K (S A) (α A a) = α A (fiber K A a) • D K (S A) (ξ A) := by
  have hd := congrArg (KaehlerDifferential.map K K A (S A)) (d_fiber A a)
  rw [map_smul,map_D,map_D,← IsScalarTower.algebraMap_smul (S A)] at hd
  exact hd

omit [IsScalarTower K (Polynomial K) A] in
@[simp] theorem Ptop_apply (a : A) : Ptop A (α A a) = α A (P A a) :=
  sectionDerivation_algebraMap _ _ _

theorem Ptop_base (c : K) :
    Ptop A (algebraMap K (S A) c) = algebraMap K (S A) (rationalParameter.deriv c) :=
  sectionParameter_rule (P A) (param_scalar K A) _ c

theorem lift_raw (a : A) : spatialSection (Ptop A) (Ptop_base A) 1 (raw A a) =
    α A a • exactWedge ℚ (fun _ : Fin 1 => ξ A) := by
  rw [raw,map_smul,exactWedge,spatialSection,exteriorPower.map_apply_ιMulti]
  simp only [Function.comp_def,liftOne_D,ξ,Ptop_apply,P,param_x,map_zero,zero_smul,sub_zero]

theorem absolute_top (a : A) : D ℚ (S A) (α A a) =
    α A (fiber K A a) • D ℚ (S A) (ξ A) + α A (P A a) • dz (S A) := by
  have h := congrArg (liftOne (Ptop A) (Ptop_base A)) (d_top A a)
  rw [map_smul,liftOne_D,liftOne_D,Ptop_apply,ξ,Ptop_apply,
    show P A (x K A) = 0 from param_x K A,map_zero,zero_smul,sub_zero] at h
  exact sub_eq_iff_eq_add.mp h

theorem raw_derivative (a : A) :
    deRhamDifferential (A := ℚ) 1 (spatialSection (Ptop A) (Ptop_base A) 1 (raw A a)) =
      canonicalWedgeDz 1 (raw A (P A a)) := by
  rw [lift_raw, d_exactWedge, raw, map_smul, canonicalWedgeDz_exactWedge]
  have he (b : S A) : exactWedge ℚ (Fin.cons b (fun _ : Fin 1 => ξ A)) =
      exteriorPower.ιMulti (S A) 2 (Matrix.vecCons (D ℚ (S A) b)
        (fun _ : Fin 1 => D ℚ (S A) (ξ A))) :=
    congrArg (exteriorPower.ιMulti (S A) 2) (Fin.comp_cons _ _ _)
  rw [he,he,absolute_top,AlternatingMap.map_vecCons_add,
    AlternatingMap.map_vecCons_smul,AlternatingMap.map_vecCons_smul,
    AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 1) rfl (by decide),smul_zero,zero_add]
  rfl

theorem raw_closed (a : A) : deRhamDifferential (A := K) 1 (raw A a) = 0 := by
  rw [raw,d_exactWedge]
  have he : exactWedge K (Fin.cons (α A a) (fun _ : Fin 1 => ξ A)) =
      exteriorPower.ιMulti (S A) 2 (Matrix.vecCons (D K (S A) (α A a))
        (fun _ : Fin 1 => D K (S A) (ξ A))) :=
    congrArg (exteriorPower.ιMulti (S A) 2) (Fin.comp_cons _ _ _)
  rw [he,d_top,AlternatingMap.map_vecCons_smul,
    AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 1) rfl (by decide),smul_zero]

end
end BinomialPowerSums.MiddleDescent.Etale
