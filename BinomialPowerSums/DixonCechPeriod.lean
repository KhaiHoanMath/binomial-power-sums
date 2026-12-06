import BinomialPowerSums.DixonProjectiveOverlap
import BinomialPowerSums.DixonProperPeriod
import BinomialPowerSums.KaehlerLieCartan
import BinomialPowerSums.SmoothParameterLift

/-! # The Dixon period in the Čech–de Rham complex of the proper cubic

The two proper-model charts and their scheme-theoretic overlap give the
degree-one Čech–de Rham quotient. Restriction to the étale period chart
commutes with the parameter connection. Its composition with formal residue
sends the global invariant cocycle to the full alternating cubic series.
-/
namespace BinomialPowerSums.DixonElliptic.ProperCech
open KaehlerDifferential FullAffine ProjectiveModel
open TwoChartCartan KaehlerLie PeriodSubquotient RelativePeriodAlgebra
open scoped KaehlerDifferential Differential
noncomputable section
attribute [local instance] rationalParameter
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] CentralBinomialGeometry.algBaseExpansion
abbrev K := Affine.K
abbrev t : K := RatFunc.X
abbrev A := FullAffine.Ring t
abbrev B := ProjectiveModel.OverlapRing t
abbrev left : A →ₐ[K] B := IsScalarTower.toAlgHom K A B
abbrev right : A →ₐ[K] B := ProjectiveModel.second t
abbrev w : Ω[A⁄K] := invariantForm t Affine.generic_discriminant
abbrev ČechH1 := TwoChartCartan.H₁ left right

private theorem regular : Submodule.span A {w} = ⊤ := span_invariant t Affine.generic_discriminant
private def chartLift : Lift K A := by
  let := FullAffine.smooth t Affine.generic_discriminant
  let h := SmoothParameterLift.exists_derivation K A
  exact ⟨h.choose,h.choose_spec⟩

private def overlapLift (L : Lift K A) : Lift K B where
  P := liftEtale B L.P
  onBase c := by
    rw [IsScalarTower.algebraMap_apply K A B,liftEtale_algebraMap,L.onBase,
      ← IsScalarTower.algebraMap_apply]

private def localLifts : TwoChartCartan.Lifts left right :=
  cechLifts left right chartLift chartLift (overlapLift chartLift)
    (fun a => (liftEtale_algebraMap B chartLift.P a).symm) w regular

/-- The connection on the first cohomology of the Čech–de Rham complex
associated to the actual two-chart cover of the proper model. -/
def connection := localLifts.connection

/-- The connection is induced by parameter vector fields on the complete
affine charts and their common principal localization. -/
theorem exists_parameter_lifts :
    ∃ (L R : Lift K A) (O : Lift K B) (hl : ∀ a, left (L.P a) = O.P (left a)),
      connection = (cechLifts left right L R O hl w (span_invariant t Affine.generic_discriminant)).connection :=
  ⟨chartLift,chartLift,overlapLift chartLift,(fun a => (liftEtale_algebraMap B chartLift.P a).symm),rfl⟩

/-- The invariant form is represented by the two regular affine forms w and
−w, with zero overlap primitive. -/
def cocycle : LinearMap.ker (coboundary left right) := by
  refine ⟨(w,-w,0),?_⟩
  change TwoChartCartan.pull right (-w) - TwoChartCartan.pull left w - D K B 0 = 0
  have h : TwoChartCartan.pull right w = -(TwoChartCartan.pull left w) := overlap_forms t Affine.generic_discriminant
  rw [map_neg,h,neg_neg,map_zero,sub_self,sub_self]

/-- The Čech class of the invariant cocycle. -/
def invariantClass : ČechH1 := Submodule.Quotient.mk cocycle

private abbrev etale : A →ₐ[K] Affine.A :=
  pointMap t Affine.x Affine.y Affine.coordinates_satisfy

private def etaleLift : Lift K Affine.A :=
  ⟨EtaleCurveDeRham.param K Affine.A,EtaleCurveDeRham.param_scalar K Affine.A⟩

/-- Restrict affine differential classes by pulling back one-forms. -/
def toEtale : (Ω[A⁄K] ⧸ (D K A).toLinearMap.range) →ₗ[K] Affine.deRhamH1 :=
  (D K A).toLinearMap.range.liftQ ((D K Affine.A).toLinearMap.range.mkQ.comp (TwoChartCartan.pull etale)) <| by
    rintro _ ⟨a,rfl⟩
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨etale a,(TwoChartCartan.pull_D etale a).symm⟩

private theorem oldLie (ω : Ω[Affine.A⁄K]) :
    etaleLift.forms.deriv ω = (EtaleCurveDeRham.formConnection K Affine.A).deriv ω := by
  let F := EtaleCurveDeRham.formEquiv K Affine.A
  have hx : F (D K Affine.A Affine.x)=1 := by simp [F,Affine.x]
  have he : ω=(F ω) • D K Affine.A Affine.x := by
    apply F.injective
    rw [map_smul,hx,smul_eq_mul,mul_one]
  conv_lhs => rw [he]
  change etaleLift.lie ((F ω) • D K Affine.A Affine.x)=F.symm (etaleLift.P (F ω))
  rw [Lift.lie_smul,Lift.lie_D,show etaleLift.P Affine.x=0 from EtaleCurveDeRham.param_x K Affine.A,
    map_zero,smul_zero,zero_add]
  apply F.injective
  rw [map_smul,hx,smul_eq_mul,mul_one,LinearEquiv.apply_symm_apply]

private theorem toEtale_horizontal :
    (chartLift.forms.quotient _ chartLift.differential_horizontal.range_stable).Horizontal
      Affine.chartConnection toEtale := by
  intro z
  obtain ⟨ω,rfl⟩ := (D K A).toLinearMap.range.mkQ_surjective z
  change Submodule.Quotient.mk (TwoChartCartan.pull etale (chartLift.forms.deriv ω)) =
    Submodule.Quotient.mk ((EtaleCurveDeRham.formConnection K Affine.A).deriv
      (TwoChartCartan.pull etale ω))
  rw [← oldLie]
  apply (Submodule.Quotient.eq _).mpr
  exact ⟨homotopy etale chartLift etaleLift ω,(cartan etale chartLift etaleLift w regular ω).symm⟩

/-- Restriction on the two-chart quotient followed by integration on the formal branch. -/
def period : ČechH1 →ₗ[K] FormalResidue.L :=
  FormalResidue.pairing.comp (toEtale.comp (restrictLeft (l:=left) (r:=right)))

theorem period_horizontal : connection.Horizontal CentralBinomialGeometry.expansionConnection period := by
  intro a
  change FormalResidue.pairing (toEtale (restrictLeft (localLifts.connection.deriv a)))=_
  rw [restrictLeft_horizontal localLifts]
  change FormalResidue.pairing (toEtale ((chartLift.forms.quotient _ chartLift.differential_horizontal.range_stable).deriv (restrictLeft a))) = _
  rw [toEtale_horizontal]
  exact FormalResidue.pairing_horizontal (toEtale (restrictLeft a))

theorem period_invariantClass : period invariantClass =
    HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk fun n ↦ (alternating 3 n : ℚ)) :=
  Affine.pairing_restrictedForm

/-- The differential span of the entire Dixon series is the image of the
cyclic submodule of the invariant Čech class. -/
theorem period_cyclic :
    (connection.cyclic invariantClass).map period =
      CentralBinomialGeometry.expansionConnection.cyclic
        (HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk fun n ↦ (alternating 3 n : ℚ))) := by
  rw [← period_invariantClass]
  exact cyclic_map _ _ _ period_horizontal _

end
end BinomialPowerSums.DixonElliptic.ProperCech
