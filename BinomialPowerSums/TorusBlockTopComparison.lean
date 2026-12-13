import BinomialPowerSums.TorusBlockCohomology

/-! # Surjective top comparison for blocks without interval directions

The scalar divergence quotient maps onto the actual absolute top de Rham
cohomology of the empty face. This is the reverse direction needed to bound
the intrinsic cohomology of a torus by an explicit calculation of densities.
-/

namespace BinomialPowerSums.TorusBlockCohomology
open RelativeTopDeRham FaceStratumDeRham FaceStratumCech PeriodSubquotient
open AlgebraicGeometry CategoryTheory UniversalExterior ParameterCotangent
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Differential K] (n : ℕ)
  (B : MvPolynomial (Index (n+1) 0) K)

private def topCycles : Form B ∅ (n+1) →ₗ[K] LinearMap.ker (d B ∅ (n+1)) :=
  (LinearMap.id : Form B ∅ (n+1) →ₗ[K] Form B ∅ (n+1)).codRestrict _ (by
    intro a
    funext w
    have h := Fintype.card_le_of_injective w.1 w.1.injective
    simp at h)

private def topClassMap : FrameForms B finSumFinEquiv (n+1) →ₗ[K]
    LinearCohom (d B ∅ n) (d B ∅ (n+1)) :=
  (boundariesInCycles (d B ∅ n) (d B ∅ (n+1))).mkQ.comp
    ((topCycles n B).comp ((pullback B ∅ (n+1)).comp (Submodule.subtype _)))

omit [Differential K] in
private theorem topClassMap_boundary (a : FrameForms B finSumFinEquiv n) :
    topClassMap n B (frameD B finSumFinEquiv n a)=0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨pullback B ∅ n a.1, ?_⟩
  exact d_pullback B ∅ a.1

private def quotientToFace :
    (FrameForms B finSumFinEquiv (n+1) ⧸ LinearMap.range (frameD B finSumFinEquiv n)) →ₗ[K]
      LinearCohom (d B ∅ n) (d B ∅ (n+1)) :=
  (LinearMap.range (frameD B finSumFinEquiv n)).liftQ (topClassMap n B) (by
    rintro _ ⟨a,rfl⟩
    exact topClassMap_boundary n B a)

omit [Differential K] in
private theorem quotientToFace_surjective : Function.Surjective (quotientToFace n B) := by
  intro x
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b,hb⟩ := pullback_surjective B ∅ (n+1) a.1
  let b' : FrameForms B finSumFinEquiv (n+1) := ⟨b,fun _ j => Fin.elim0 j⟩
  refine ⟨Submodule.Quotient.mk b', ?_⟩
  apply congrArg (Submodule.Quotient.mk (p := boundariesInCycles (d B ∅ n) (d B ∅ (n+1))))
  exact Subtype.ext hb

private theorem quotientToFace_horizontal :
    (topCohomologyConnection B finSumFinEquiv).Horizontal (stratumHConnection B ∅ n)
      (quotientToFace n B) := by
  intro x
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- The ordinary density quotient surjects onto the actual top cohomology
of the empty face, with no positive face terms. -/
def topToFace : OpenTop B →ₗ[K] LinearCohom (d B ∅ n) (d B ∅ (n+1)) :=
  (quotientToFace n B).comp (affineTopCohomologyEquiv B finSumFinEquiv).symm.toLinearMap

omit [Differential K] in
theorem topToFace_surjective : Function.Surjective (topToFace n B) :=
  (quotientToFace_surjective n B).comp (affineTopCohomologyEquiv B finSumFinEquiv).symm.surjective

theorem topToFace_horizontal :
    (openConnection B).Horizontal (stratumHConnection B ∅ n) (topToFace n B) := by
  intro x
  let e := affineTopCohomologyEquiv B finSumFinEquiv
  have he := affineTopCohomologyEquiv_horizontal B finSumFinEquiv
  have hh : e.symm ((openConnection B).deriv x)=
      (topCohomologyConnection B finSumFinEquiv).deriv (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact ((he (e.symm x)).trans (congrArg _ (e.apply_symm_apply x))).symm
  exact (congrArg (quotientToFace n B) hh).trans (quotientToFace_horizontal n B (e.symm x))

/-- Any Serre property checked directly on the top density quotient holds
for the actual top absolute cohomology of the empty face. -/
theorem face_top_mem {P : DifferentialProperty.{0,0} K} (hP : SerreClosed P)
    (h : P (openConnection B)) : P (stratumHConnection B ∅ n) :=
  hP.of_horizontal_surjective _ _ (topToFace n B) (topToFace_horizontal n B)
    (topToFace_surjective n B) h

end

noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard RelativePeriodAlgebra.rationalParameter smooth_faceStructure

/-- The calculation of the scalar top quotient controls the intrinsic
Gauss--Manin connection of the actual affine scheme in the same degree. -/
theorem intrinsic_top_mem (n : ℕ) (B : MvPolynomial (Index (n+1) 0) K)
    {P : DifferentialProperty.{0,0} K} (hP : SerreClosed P)
    (h : P (openConnection B)) :
    P (gaussManinConnection
      (Spec.map (CommRingCat.ofHom (algebraMap K (FaceRing B ∅)))) ((n+1:ℕ):ℤ)) := by
  have hs := face_top_mem n B hP h
  have hh := hP.equiv _ _ (stratumPositiveHyperEquiv B ∅ n)
    (stratumPositiveHyperEquiv_horizontal B ∅ n) hs
  let e := (faceStructureHyperIso B ∅ (n+1:ℕ)).toLinearEquiv
  apply hP.equiv _ _ e.symm _ hh
  intro y
  apply e.injective
  change e (e.symm ((stratumHyperConnection B ∅ (n+1)).deriv y)) =
    e ((gaussManinConnection
      (Spec.map (CommRingCat.ofHom (algebraMap K (FaceRing B ∅)))) ((n+1:ℕ):ℤ)).deriv (e.symm y))
  rw [e.apply_symm_apply]
  exact ((faceStructureHyperIso_horizontal B ∅ (n+1) (e.symm y)).trans
    (congrArg _ (e.apply_symm_apply y))).symm

end
end BinomialPowerSums.TorusBlockCohomology
