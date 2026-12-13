import BinomialPowerSums.MiddleDescentPlane
import BinomialPowerSums.MiddleDescentDixonForm

/-! # The smooth projective cubic for the ordinary Franel period

The rational parameter `z²/(1-2z)³` defines a smooth projective member
of the Dixon family over ℚ(z). The discriminant factorization is checked
explicitly. This file supplies the geometric model and its regular form;
the comparison with the ordinary generating series is made separately.
-/
namespace BinomialPowerSums.Franel.DixonPullback
open CategoryTheory AlgebraicGeometry DixonElliptic DixonElliptic.ProjectiveModel
open PeriodSubquotient ParameterCotangent RelativePeriodAlgebra ProjectivePolynomialChart
noncomputable section
attribute [local instance] rationalParameter HasDerivedCategory.standard
local notation "K" => RatFunc ℚ
local notation "z" => (RatFunc.X : K)

def rationalGauge : K := (1-2*z)⁻¹
def rationalParameter : K := z^2*rationalGauge^3

private theorem linear_factor_ne_zero (a : ℚ) : (1-RatFunc.C a*z : K)≠0 := by
  have hp : (1-Polynomial.C a*Polynomial.X : Polynomial ℚ)≠0 := by
    intro h
    have hh := congrArg (Polynomial.eval 0) h
    norm_num at hh
  simpa only [map_sub,map_one,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_X] using
    RatFunc.algebraMap_ne_zero hp

theorem gauge_denominator_ne_zero : (1-2*z : K)≠0 := by
  simpa using linear_factor_ne_zero 2

theorem parameter_ne_zero : rationalParameter≠0 :=
  mul_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero)
    (pow_ne_zero _ (inv_ne_zero gauge_denominator_ne_zero))

theorem discriminant_factorization :
    rationalParameter^3*(1-27*rationalParameter)=
      z^6*(1+z)^2*(1-8*z)*rationalGauge^12 := by
  have hg : (1-2*z)*rationalGauge=1 := mul_inv_cancel₀ gauge_denominator_ne_zero
  have h3 : (1-2*z)^3*rationalGauge^3=1 := by rw [← mul_pow,hg]; norm_num
  unfold rationalParameter
  linear_combination -z^6*rationalGauge^9*h3

theorem parameter_discriminant_ne_zero :
    rationalParameter^3*(1-27*rationalParameter)≠0 := by
  rw [discriminant_factorization]
  have ha : (1+z : K)≠0 := by simpa using linear_factor_ne_zero (-1)
  have hb : (1-8*z : K)≠0 := by simpa using linear_factor_ne_zero 8
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ RatFunc.X_ne_zero) (pow_ne_zero _ ha)) hb)
      (pow_ne_zero _ (inv_ne_zero gauge_denominator_ne_zero))

abbrev ordinaryCurve := model rationalParameter
abbrev ordinaryStructure := toBase rationalParameter

theorem ordinary_smooth : Smooth ordinaryStructure :=
  (smooth_proper rationalParameter parameter_discriminant_ne_zero).1

theorem ordinary_proper : IsProper ordinaryStructure := inferInstance

private def planeIndex : Option (Fin 2) ≃ Fin 1 × Idx :=
  Fintype.equivOfCardEq (by simp [Idx])

def ordinaryPlaneImmersion : ordinaryCurve ⟶ projectiveSpace (Option (Fin 2)) K :=
  ReducedCharts.inclusion (closedLocus rationalParameter) ≫
    ExtensionEmbedding.embed (Module.Basis.singleton (Fin 1) K) planeIndex

theorem ordinaryPlaneImmersion_closed : IsClosedImmersion ordinaryPlaneImmersion := by
  unfold ordinaryPlaneImmersion
  infer_instance

theorem ordinaryPlaneImmersion_over :
    ordinaryPlaneImmersion ≫ structureMap (Option (Fin 2)) K=ordinaryStructure := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) := Spec.map_id _
  rw [ordinaryPlaneImmersion,Category.assoc,ExtensionEmbedding.embed_over,h,Category.comp_id]
  rfl

attribute [local instance] ordinary_smooth

/-- The model comes with a genuine closed immersion in the projective plane. -/
theorem ordinary_projective : ProjectiveDegree 1 (gaussManinConnection ordinaryStructure 1) :=
  ⟨ordinaryCurve,ordinaryStructure,ordinary_smooth,2,ordinaryPlaneImmersion,
    ordinaryPlaneImmersion_closed,ordinaryPlaneImmersion_over,Connection.IsSubquotientOf.refl _⟩

def ordinaryInvariantForm :=
  properInvariantForm rationalParameter parameter_ne_zero parameter_discriminant_ne_zero

end
end BinomialPowerSums.Franel.DixonPullback


/-! # The regular differential on the ordinary cubic's étale chart

An explicit standard étale chart of the pulled Dixon cubic. The invariant
form extends across the complete smooth projective curve, and its
restriction is computed in the genuine relative Kähler module.
-/
namespace BinomialPowerSums.Franel.DixonPullback.Chart
open DixonElliptic Polynomial RelativePeriodAlgebra EtaleCurveDeRham
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace KaehlerDifferential
open SchemeForms FullAffine ProjectiveModel UniversalExterior
open scoped Polynomial KaehlerDifferential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] RelativePeriodAlgebra.rationalParameter HasDerivedCategory.standard
attribute [local instance 2500] CentralBinomialGeometry.algBaseExpansion
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
abbrev K := RatFunc ℚ
instance : (curve rationalParameter).IsElliptic where
  isUnit := isUnit_iff_ne_zero.mpr
    ((discriminant rationalParameter).symm ▸ parameter_discriminant_ne_zero)

abbrev W := (curve (rationalParameter : K)).toAffine

/-- The standard étale algebra obtained by removing the vertical ramification. -/
def chart : StandardEtalePair (Polynomial K) where
  f := W.polynomial
  monic_f := WeierstrassCurve.Affine.monic_polynomial
  g := W.polynomial.derivative
  cond := ⟨1,0,1,by simp⟩

abbrev A := chart.Ring
instance algebraBase : Algebra K A := ((algebraMap (Polynomial K) A).comp (Polynomial.C : K →+* Polynomial K)).toAlgebra
instance scalarTower : IsScalarTower K (Polynomial K) A := IsScalarTower.of_algebraMap_eq' rfl

/-- This chart is a principal open of the genuine Weierstrass coordinate ring. -/
def chartEquiv : A ≃ₐ[Polynomial K]
    Localization.Away (WeierstrassCurve.Affine.CoordinateRing.mk W W.polynomial.derivative) :=
  chart.equivAwayAdjoinRoot

private theorem derivative_ne_zero : W.polynomial.derivative ≠ 0 := by
  exact Polynomial.derivative_ne_zero.mpr (by simp)

instance : IsDomain A := by
  let g := WeierstrassCurve.Affine.CoordinateRing.mk W W.polynomial.derivative
  have h : g ≠ 0 := AdjoinRoot.mk_ne_zero_of_natDegree_lt
    WeierstrassCurve.Affine.monic_polynomial derivative_ne_zero
    (Polynomial.natDegree_derivative_lt (by simp))
  let : IsDomain (Localization.Away g) := IsLocalization.Away.isDomain _ h
  exact chartEquiv.toRingEquiv.isDomain_iff.mpr inferInstance

def t : A := algebraMap K A rationalParameter
def x : A := EtaleCurveDeRham.x K A
def y : A := chart.X
def Y : A := 2 * y + x + t

private theorem equation : y ^ 2 + x * y + t * y = x ^ 3 := by
  have e := chart.hasMap_X.1
  change aeval y W.polynomial = 0 at e
  simp only [WeierstrassCurve.Affine.polynomial, curve, W, map_sub, map_add, map_mul,
    map_pow, aeval_X, aeval_C, map_one, map_zero, one_mul, zero_mul, add_zero] at e
  change y ^ 2 + (x + t) * y - x ^ 3 = 0 at e
  linear_combination e

theorem square_Y : Y ^ 2 = 4 * x ^ 3 + (x + t) ^ 2 :=
  complete_square equation

theorem unit_Y : IsUnit Y := by
  have h := chart.hasMap_X.2
  change IsUnit (aeval y W.polynomial.derivative) at h
  have ep : W.polynomial.derivative = 2 * Polynomial.X + Polynomial.C (Polynomial.X + Polynomial.C rationalParameter) := by
    simp only [WeierstrassCurve.Affine.polynomial, Polynomial.derivative_sub, Polynomial.derivative_add,
      Polynomial.derivative_pow, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, W, curve, map_one, one_mul, mul_one, zero_mul, zero_add, sub_zero]
    norm_num [map_natCast]
    exact map_ofNat Polynomial.C 2
  rw [ep] at h
  have scal (a : K) : algebraMap (Polynomial K) A (Polynomial.C a) = algebraMap K A a :=
    (IsScalarTower.algebraMap_apply K (Polynomial K) A a).symm
  simpa only [map_add, map_mul, map_ofNat, aeval_X, aeval_C, Y, x, t, EtaleCurveDeRham.x,
    scal, add_assoc] using h

def inverseY : A := ↑(unit_Y.unit⁻¹)

@[simp] theorem Y_mul_inverse : Y * inverseY = 1 := by
  rw [← unit_Y.unit_spec]
  exact Units.val_inv _

/-- The chart's relative de Rham H¹, using its actual module of Kähler differentials. -/
abbrev deRhamH1 := H1 K A

/-- The class of the invariant differential dx/(2y+x+t). -/
def invariantClass : deRhamH1 := classOf K A inverseY

/-- The Gauss–Manin connection induced by parameter differentiation on this chart. -/
def chartConnection : PeriodSubquotient.Connection K deRhamH1 := connection K A

theorem coordinates_satisfy : FullAffine.equation (algebraMap K A rationalParameter) x y=0 := by
  have e := chart.hasMap_X.1
  change Polynomial.aeval y W.polynomial = 0 at e
  simp only [WeierstrassCurve.Affine.polynomial, curve, W, map_sub, map_add, map_mul,
    map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, map_zero, one_mul, zero_mul, add_zero] at e
  exact e

/-- The full-chart differential evaluated on the principal étale open. -/
def restrictedForm : Ω[A⁄K] :=
  value rationalParameter parameter_discriminant_ne_zero x y coordinates_satisfy

theorem restrictedForm_eq : restrictedForm = inverseY • KaehlerDifferential.D K A x := by
  have h := (value_coordinates rationalParameter parameter_discriminant_ne_zero x y coordinates_satisfy).1
  change Y • restrictedForm = _ at h
  rw [← h,smul_smul,mul_comm,Y_mul_inverse,one_smul]

theorem restricted_class : (KaehlerDifferential.D K A).toLinearMap.range.mkQ restrictedForm =
    invariantClass := by
  rw [restrictedForm_eq]
  unfold invariantClass classOf
  congr 1

/-- The ring map to the étale de Rham chart is the principal localization
followed by the presentation isomorphism. -/
theorem pointMap_is_localization :
    (pointMap rationalParameter x y coordinates_satisfy).toRingHom =
      chartEquiv.symm.toRingHom.comp (algebraMap W.CoordinateRing
        (Localization.Away (WeierstrassCurve.Affine.CoordinateRing.mk W W.polynomial.derivative))) := by
  let R := W.CoordinateRing
  let L := Localization.Away (WeierstrassCurve.Affine.CoordinateRing.mk W W.polynomial.derivative)
  let ψ := chartEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom (Polynomial K) R L)
  have h : pointMap rationalParameter x y coordinates_satisfy = ψ.restrictScalars K := by
    apply point_ext
    · rw [pointMap_x]
      exact (ψ.commutes Polynomial.X).symm
    · rw [pointMap_y]
      change y = chartEquiv.symm (algebraMap R L (AdjoinRoot.root W.polynomial))
      apply chartEquiv.injective
      rw [AlgEquiv.apply_symm_apply]
      change chart.equivAwayAdjoinRoot chart.X =
        algebraMap (AdjoinRoot chart.f) (Localization.Away (AdjoinRoot.mk chart.f chart.g)) (AdjoinRoot.root chart.f)
      exact chart.lift_X (S := Localization.Away (AdjoinRoot.mk chart.f chart.g)) _ ⟨by
        rw [Polynomial.aeval_algebraMap_apply,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self,map_zero], by
        rw [Polynomial.aeval_algebraMap_apply,AdjoinRoot.aeval_eq]
        exact IsLocalization.Away.algebraMap_isUnit ..⟩
  exact congrArg AlgHom.toRingHom h

/-- The period chart is an actual open subscheme of the smooth proper curve. -/
def chartInSmoothProper :
    Spec (.of A) ⟶ ProjectiveModel.model (rationalParameter : K) :=
  Spec.map (CommRingCat.ofHom (pointMap rationalParameter x y coordinates_satisfy).toRingHom) ≫
    ProjectiveModel.chartMap rationalParameter true parameter_ne_zero

instance : IsOpenImmersion chartInSmoothProper := by
  have := ProjectiveModel.chart_open (rationalParameter : K) true parameter_ne_zero
  unfold chartInSmoothProper
  rw [pointMap_is_localization,CommRingCat.ofHom_comp,Spec.map_comp]
  have : IsIso (CommRingCat.ofHom chartEquiv.symm.toRingHom) :=
    inferInstanceAs (IsIso chartEquiv.toRingEquiv.toCommRingCatIso.inv)
  infer_instance

local notation "T" => (rationalParameter : K)
local notation "d" => chartInSmoothProper
local notation "p" => (toBase T)
attribute [local instance] ProjectiveModel.chart_open
theorem etaleChart_over : d ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K A)) := by
  let f := chartMap T true parameter_ne_zero
  let α := pointMap T x y coordinates_satisfy
  let a := Spec.map (CommRingCat.ofHom α.toRingHom)
  change (a ≫ f) ≫ p = _
  rw [Category.assoc,chart_over,← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext α.commutes)

/-- Agreement before passing to hypercohomology. -/
theorem properInvariantForm_etale :
    (omegaSheaf p).obj.map (homOfLE (show d ''ᵁ ⊤ ≤ ⊤ from le_top)).op
      (properInvariantForm T parameter_ne_zero parameter_discriminant_ne_zero) =
      regularize p (d ''ᵁ ⊤) (pullOne (chartCoordinates p d etaleChart_over)
        (inverseY • D K A x)) := by
  let f := chartMap T true parameter_ne_zero
  let α := pointMap T x y coordinates_satisfy
  let a := Spec.map (CommRingCat.ofHom α.toRingHom)
  have hdf : a ≫ f = d := rfl
  let V := d ''ᵁ ⊤
  let U := chartOpen T parameter_ne_zero true
  have hVU : V ≤ U := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := hz
    exact ⟨a x,trivial,rfl⟩
  let i : V ⟶ U := homOfLE hVU
  let φ := chartCoordinates p d etaleChart_over
  have hform : (omegaPresheaf p).map i.op (chartForm T parameter_ne_zero parameter_discriminant_ne_zero true) =
      pullOne φ restrictedForm := by
    change pullOne _ (pullOne (chartCoordinateMap T parameter_ne_zero true) _) = _
    rw [← pullOne_comp,chartCoordinates_restrict p α f d _ etaleChart_over hdf i,pullOne_comp]
    rfl
  let g := chartForm T parameter_ne_zero parameter_discriminant_ne_zero true
  have hres : (omegaSheaf p).obj.map i.op (regularize p U g) = regularize p V (pullOne φ restrictedForm) :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (regularize_restrict p i)) g).symm.trans
      (congrArg (fun w => regularize p V w) hform)
  rw [← restrictedForm_eq,← hres]
  have h := congrArg ((omegaSheaf p).obj.map i.op)
    (properInvariantForm_restrict T parameter_ne_zero parameter_discriminant_ne_zero true)
  erw [← ModuleCat.comp_apply,← Functor.map_comp] at h
  exact h


end
end BinomialPowerSums.Franel.DixonPullback.Chart
