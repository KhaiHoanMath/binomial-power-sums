import BinomialPowerSums.DerivedSheafConnection

/-! # Scalar restriction and affine hypercohomology

The affine comparison identifies the underlying rational vector space of a
derived section group over the parameter field with the derived section group
of its rational complex. Thus the map of rational sheaves induces an actual
endomorphism of the underlying rational space of the K-valued group.
-/

namespace BinomialPowerSums.AffineRegular
open CategoryTheory RelativeTopDeRham RelativePeriodAlgebra AffineCechLifting
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] HasDerivedCategory.standard
variable {K A : Type} [Field K] [CharZero K] [CommRing A]

/-- Sections in rational coefficients and sections in the parameter field
give the same derived cohomology after scalar restriction on an acyclic complex. -/
def restrictHypercohomologyIso (F : CochainComplex (VectorSheaf K A) ℕ)
    (hF : ∀ n, AcyclicOnPrincipalCovers (F.X n)) (q : ℕ) :
    (ModuleCat.restrictScalars (algebraMap ℚ K)).obj (hypercohomology F (q:ℤ)) ≅
      hypercohomology (rationalComplex F) (q:ℤ) := by
  let U := ModuleCat.restrictScalars (algebraMap ℚ K)
  let C := ((globalSectionsFunctor K A).mapHomologicalComplex (.up ℕ)).obj F
  haveI := isIso_comparisonOnCohomology_of_principal_acyclic F hF (q:ℤ)
  haveI := isIso_comparisonOnCohomology_of_principal_acyclic (rationalComplex F)
    (fun n ↦ principal_acyclic_restrictRational _ (hF n)) (q:ℤ)
  exact U.mapIso ((asIso (comparisonOnCohomology F (q:ℤ))).symm ≪≫ ordinarySectionsCohomologyIso F q) ≪≫
    ((C.sc q).mapHomologyIso U).symm ≪≫ (ordinarySectionsCohomologyIso (rationalComplex F) q).symm ≪≫
    asIso (comparisonOnCohomology (rationalComplex F) (q:ℤ))


variable [Differential K] {t c : ℕ} (B : MvPolynomial (Index t c) K)

/-- The action of the sheafwise parameter derivative on the underlying
rational vector space of the actual K-valued hypercohomology. -/
def chartIntrinsicParameterMap (q : ℕ) :
    (ModuleCat.restrictScalars (algebraMap ℚ K)).obj (hypercohomology (chartSheafComplex B finSumFinEquiv) (q:ℤ)) ⟶
    (ModuleCat.restrictScalars (algebraMap ℚ K)).obj (hypercohomology (chartSheafComplex B finSumFinEquiv) (q:ℤ)) :=
  let e := restrictHypercohomologyIso (chartSheafComplex B finSumFinEquiv) (chart_acyclicOnPrincipalCovers B) q
  e.hom ≫ derivedCohomologyMap (chartParameterCochainMap B finSumFinEquiv) (q:ℤ) ≫ e.inv

end
end BinomialPowerSums.AffineRegular
