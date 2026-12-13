import BinomialPowerSums.PointDeRhamSections
import BinomialPowerSums.AffineHypercohomologyValue
import BinomialPowerSums.KatzOdaPresheafIso
import BinomialPowerSums.TorusResidue

/-! # The Gauss–Manin connection on Spec ℚ(z)

The class of the unit is horizontal because it lifts to the closed
absolute unit. It is a basis in degree zero. The Leibniz rule then
identifies the actual connecting operation with differentiation on the
parameter field. This accounts for the scalar summand of the period
reduction by a smooth proper scheme.
-/

namespace BinomialPowerSums.PointGaussManin
open CategoryTheory AlgebraicGeometry ParameterCotangent UniversalExterior
open RelativePeriodAlgebra VectorSheafScalars PeriodSubquotient DivisorialLog Opposite
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

private abbrev X := Spec (CommRingCat.of K)
private abbrev π : X ⟶ Spec (.of K) := 𝟙 _
private abbrev H := hyperFunctor ℚ point 0
private abbrev e := relativeHyperIso algebraPresheaf 0
private abbrev V := hypercohomology (fromAlgebraPresheaf algebraPresheaf) 0

private theorem id_eq_structure :
    π = Spec.map (CommRingCat.ofHom (algebraMap K K)) := by
  rw [show CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) from rfl]
  exact (Spec.map_id _).symm

private def algebraIso : SchemeForms.regularAlgebras π ≅ algebraPresheaf :=
  eqToIso (congrArg SchemeForms.regularAlgebras id_eq_structure) ≪≫ affineAlgebrasIso K K

private theorem hV : (katzOdaSequence algebraPresheaf).ShortExact :=
  ShortComplex.shortExact_of_iso (katzOdaSequenceIso algebraIso) (katzOdaSequence_shortExact π)

private abbrev conn := katzOdaConnectionOfExact hV 0
private abbrev d := TorusResidue.scalarConnection («K» := K)
private def absoluteClass : hypercohomology absolute 0 :=
  (exists_valueZero absolute absoluteOne absoluteOne_closed).choose

private theorem absoluteClass_value : valueZero absolute absoluteClass = absoluteOne :=
  (exists_valueZero absolute absoluteOne absoluteOne_closed).choose_spec

/-- The class of the unit in relative de Rham cohomology. -/
def unitClass : V := e.inv (H.map proj absoluteClass)

private theorem unitClass_value :
    valueZero relative (e.hom unitClass) = (proj.f 0).hom.app (op ⊤) absoluteOne := by
  rw [unitClass, Iso.inv_hom_id_apply, valueZero_natural, absoluteClass_value]

/-- The absolute unit lifts the relative unit as a cohomology class. -/
theorem unitClass_horizontal : conn.deriv unitClass = 0 := by
  have h : H.map proj ≫ katzOdaBoundaryOfExact hV 0 = 0 :=
    HypercohomologyExact.map_g_boundary (DerivedOpenDirectImage.sections ℚ point) 0 hV
      (shiftDelayIso relative)
  change e.inv (katzOdaBoundaryOfExact hV 0 (e.hom (e.inv (H.map proj absoluteClass)))) = (0 : V)
  rw [Iso.inv_hom_id_apply]
  have hz : katzOdaBoundaryOfExact hV 0 (H.map proj absoluteClass) = 0 :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) absoluteClass
  rw [hz, map_zero]

private theorem scalar_value (a : K) :
    valueZero relative (e.hom (a • unitClass)) =
      ((scalarRelative algebraPresheaf a).f 0).hom.app (op ⊤)
        ((proj.f 0).hom.app (op ⊤) absoluteOne) := by
  have hs : e.hom (a • unitClass) = H.map (scalarRelative algebraPresheaf a) (e.hom unitClass) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (relativeHyperIso_scalar algebraPresheaf 0 a))
      unitClass
  rw [hs, valueZero_natural, unitClass_value]

private theorem unitClass_basis : Function.Bijective (fun a : K => a • unitClass) := by
  constructor
  · intro a b hab
    apply scalar_proj_one_bijective.1
    exact (scalar_value a).symm.trans
      ((congrArg (fun z : V => valueZero relative (e.hom z)) hab).trans (scalar_value b))
  · intro y
    obtain ⟨a, ha⟩ := scalar_proj_one_bijective.2 (valueZero relative (e.hom y))
    refine ⟨a, (ModuleCat.mono_iff_injective e.hom).mp inferInstance ?_⟩
    apply valueZero_injective relative
    exact (scalar_value a).trans ha

private def scalarEquiv : K ≃ₗ[K] V :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton K V unitClass) unitClass_basis

private theorem scalarEquiv_horizontal : d.Horizontal conn scalarEquiv.toLinearMap := by
  intro a
  change rationalParameter.deriv a • unitClass = conn.deriv (a • unitClass)
  rw [conn.leibniz, unitClass_horizontal, smul_zero, add_zero]

private def structureEquiv : hypercohomology (sheafDeRhamComplex π) 0 ≃ₗ[K] V :=
  ((hyperFunctor K point 0).mapIso (algebraPresheafComplexIso algebraIso)).toLinearEquiv

private theorem structureEquiv_horizontal :
    (gaussManinConnection π 0).Horizontal conn structureEquiv.toLinearMap :=
  katzOdaConnectionOfExact_iso algebraIso (katzOdaSequence_shortExact π) hV 0

/-- The canonical identification of degree-zero de Rham hypercohomology
of the parameter point with the parameter field. -/
def pointEquiv : hypercohomology (sheafDeRhamComplex (𝟙 (Spec (.of K)))) 0 ≃ₗ[K] K :=
  structureEquiv.trans scalarEquiv.symm

/-- The Katz–Oda connection corresponds to scalar differentiation. -/
theorem pointEquiv_horizontal :
    (gaussManinConnection (𝟙 (Spec (.of K))) 0).Horizontal
      (TorusResidue.scalarConnection («K» := K)) pointEquiv.toLinearMap := by
  intro x
  apply scalarEquiv.injective
  change scalarEquiv (scalarEquiv.symm (structureEquiv ((gaussManinConnection π 0).deriv x))) =
    scalarEquiv (d.deriv (scalarEquiv.symm (structureEquiv x)))
  rw [LinearEquiv.apply_symm_apply]
  exact (structureEquiv_horizontal x).trans
    ((congrArg conn.deriv (scalarEquiv.apply_symm_apply (structureEquiv x)).symm).trans
      (scalarEquiv_horizontal _).symm)

/-- The comparison written directly on the kernel of the universal
derivation, as used by the algebraic degree-zero model. -/
def pointKernelEquiv : hypercohomology (sheafDeRhamComplex (𝟙 (Spec (.of K)))) 0 ≃ₗ[K]
    LinearMap.ker (KaehlerDifferential.D K K).toLinearMap :=
  pointEquiv.trans
    (LinearEquiv.ofBijective (LinearMap.ker (KaehlerDifferential.D K K).toLinearMap).subtype
      ⟨Subtype.val_injective, fun a => ⟨⟨a, Subsingleton.elim _ _⟩, rfl⟩⟩).symm

private theorem pointKernelEquiv_val (x : hypercohomology (sheafDeRhamComplex (𝟙 (Spec (.of K)))) 0) :
    (pointKernelEquiv x).1 = pointEquiv x := by
  let g := (LinearMap.ker (KaehlerDifferential.D K K).toLinearMap).subtype
  let i := LinearEquiv.ofBijective g
    ⟨Subtype.val_injective, fun a => ⟨⟨a, Subsingleton.elim _ _⟩, rfl⟩⟩
  exact i.apply_symm_apply (pointEquiv x)

theorem pointKernelEquiv_horizontal :
    (gaussManinConnection (𝟙 (Spec (.of K))) 0).Horizontal
      ((TorusResidue.scalarConnection («K» := K)).restrict
        (LinearMap.ker (KaehlerDifferential.D K K).toLinearMap) (fun _ _ => Subsingleton.elim _ _))
      pointKernelEquiv.toLinearMap := by
  intro x
  apply Subtype.ext
  change (pointKernelEquiv ((gaussManinConnection π 0).deriv x)).1 =
    d.deriv (pointKernelEquiv x).1
  rw [pointKernelEquiv_val, pointKernelEquiv_val]
  exact pointEquiv_horizontal x

/-- Applied to the kernel of the universal derivation, this is exactly the
point connection used for the polynomial correction in the period module. -/
theorem pointConnection_mem {P : DifferentialProperty.{0,0} K} (hP : SerreClosed P)
    (hp : P (gaussManinConnection (𝟙 (Spec (.of K))) 0)) :
    P ((TorusResidue.scalarConnection («K» := K)).restrict
      (LinearMap.ker (KaehlerDifferential.D K K).toLinearMap) (fun _ _ => Subsingleton.elim _ _)) :=
  hP.equiv _ _ pointKernelEquiv pointKernelEquiv_horizontal hp

end
end BinomialPowerSums.PointGaussManin
