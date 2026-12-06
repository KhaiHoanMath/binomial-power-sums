import BinomialPowerSums.ProjectiveLinearFaces
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Noetherian

/-! # Scheme-theoretic closures of the faces in a common projective ambient

The closure is taken using the quotient morphism defining the face in the
open block. Restricting it back to the block recovers the original closed
subscheme, including its scheme structure.
-/

namespace BinomialPowerSums.RelativeTopDeRham

open MvPolynomial AlgebraicGeometry CategoryTheory ProjectivePolynomialChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type} [Field K] {t c : ℕ}

private theorem image_over_open {X U Y : Scheme} (q : X ⟶ U) (j : U ⟶ Y)
    [IsClosedImmersion q] [IsOpenImmersion j] [QuasiCompact (q ≫ j)] :
    IsPullback q (q ≫ j).toImage j (q ≫ j).imageι := by
  have h : IsPullback q (𝟙 X) j (q ≫ j) := by
    apply IsOpenImmersion.isPullback
    · simp
    · ext x
      simp
  apply isPullback_of_isClosedImmersion _ _ _ _ (by simp)
  rw [Scheme.Hom.imageι, Scheme.IdealSheafData.ker_subschemeι]
  ext V : 2
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  exact (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion (q ≫ j) q (𝟙 X) j h V).symm

/-- The face closed in the actual ring of the open block. -/
def closedFaceInclusion (B : MvPolynomial (Index t c) K) (s : Fin c → Option Bool) :
    Spec (.of (OpenRing B ⧸ faceIdeal B (selectedFaces s))) ⟶ Spec (.of (OpenRing B)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _))

instance (B : MvPolynomial (Index t c) K) (s : Fin c → Option Bool) :
    IsClosedImmersion (closedFaceInclusion B s) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- The defining quotient immersion followed by the open block embedding. -/
def embeddedFace (B : MvPolynomial (Index t c) K) (s : Fin c → Option Bool) :=
  closedFaceInclusion B s ≫ blockProjectiveInclusion B

instance (B : MvPolynomial (Index t c) K) (s : Fin c → Option Bool) :
    QuasiCompact (embeddedFace B s) := by apply quasiCompact_of_noetherianSpace_source

instance (B : MvPolynomial (Index t c) K) (s : Fin c → Option Bool) :
    IsImmersion (embeddedFace B s) := by unfold embeddedFace; infer_instance

/-- The homogeneous parametrization and the quotient immersion of the actual
face are the same morphism to the ambient projective space. -/
theorem embeddedFace_projectiveFaceMap (B : MvPolynomial (Index t c) K) (s : Fin c → Option Bool) :
    faceProjectiveInclusion B s ≫ projectiveFaceMap s = embeddedFace B s := by
  unfold faceProjectiveInclusion embeddedFace closedFaceInclusion blockProjectiveInclusion
    principalOpenInclusion
  simp only [Category.assoc, affineInclusion_projectiveFaceMap]
  simp only [← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  change (openFaceEquiv B s).symm (algebraMap _ (Localization.Away _)
    (restrictPolynomial s p)) = Ideal.Quotient.mk _ (algebraMap _ (OpenRing B) p)
  rw [AlgEquiv.symm_apply_eq]
  exact (openFaceEquiv_polynomial B s p).symm

private theorem ambient_reduced (σ k : Type) [Field k] : AlgebraicGeometry.IsReduced (projectiveSpace σ k) := by
  let X := projectiveSpace σ k
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    let I := x.asHomogeneousIdeal.toIdeal
    let A := HomogeneousLocalization.AtPrime (Grading σ k) I
    let L := Localization.AtPrime I
    let e := (Proj.stalkIso (Grading σ k) x).commRingCatIsoToRingEquiv
    exact isReduced_of_injective ((algebraMap A L).comp e.toRingHom)
      ((HomogeneousLocalization.val_injective (𝒜 := Grading σ k) (x := I.primeCompl)).comp e.injective)
  apply isReduced_of_isReduced_stalk

/-- The kernel of the closed linear embedding is the scheme-theoretic image
ideal of the original face quotient. The nonvanishing hypothesis ensures
that the open face is schematically dense in the projective linear subspace. -/
theorem faceClosure_ideal (B : MvPolynomial (Index t c) K) (s : Fin c → Option Bool)
    (hB : restrictPolynomial s B ≠ 0) :
    (embeddedFace B s).ker = (projectiveFaceMap (K := K) (t := t) s).ker := by
  have := ambient_reduced (Option (FreeIndex t s)) K
  have := (face_smoothProperCompactification B s hB).2.1
  have := IsSchemeTheoreticallyDominant.of_isDominant (faceProjectiveInclusion B s)
  rw [← embeddedFace_projectiveFaceMap, Scheme.Hom.ker_comp, Scheme.Hom.ker_eq_bot,
    Scheme.IdealSheafData.map_bot]

/-- The scheme-theoretic face closure is the linear projective subspace,
with its given closed immersion into the ambient space. -/
theorem faceClosure_linear (B : MvPolynomial (Index t c) K) (s : Fin c → Option Bool)
    (hB : restrictPolynomial s B ≠ 0) :
    ∃ e : (embeddedFace B s).image ≅ ambient (FreeIndex t s) K,
      e.hom ≫ projectiveFaceMap s = (embeddedFace B s).imageι := by
  let f := projectiveFaceMap (K := K) (t := t) s
  let i := (embeddedFace B s).imageι
  have hk : f.ker = i.ker := by
    change f.ker = (embeddedFace B s).ker.subschemeι.ker
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact (faceClosure_ideal B s hB).symm
  have := IsClosedImmersion.isIso_lift f i hk
  exact ⟨asIso (IsClosedImmersion.lift f i hk.le), IsClosedImmersion.lift_fac f i hk.le⟩

/-- The homogeneous linear embedding of a compatible face is over the
coefficient field. We check the scalar map on its dense open affine block. -/
theorem projectiveFaceMap_over (s : Fin c → Option Bool) :
    projectiveFaceMap (K := K) (t := t) s ≫ structureMap (Option (Index t c)) K =
      structureMap (Option (FreeIndex t s)) K := by
  let B : MvPolynomial (Index t c) K := 1
  have hB : restrictPolynomial s B ≠ 0 := by simp [B]
  have := ambient_reduced (Option (FreeIndex t s)) K
  have := (face_smoothProperCompactification B s hB).2.1
  apply ext_of_isDominant (faceProjectiveInclusion B s)
  rw [← Category.assoc, embeddedFace_projectiveFaceMap, embeddedFace, Category.assoc,
    faceProjectiveInclusion_over]
  change closedFaceInclusion B s ≫ principalOpenInclusion (polarPolynomial B) ≫ _ = _
  rw [principalOpenInclusion_over, closedFaceInclusion, ← Spec.map_comp]
  rfl

/-- The actual scheme-theoretic closure of a nonempty face is smooth over
the parameter field. -/
theorem faceClosure_smooth (B : MvPolynomial (Index t c) K) (s : Fin c → Option Bool)
    (hB : restrictPolynomial s B ≠ 0) :
    Smooth ((embeddedFace B s).imageι ≫ structureMap (Option (Index t c)) K) := by
  obtain ⟨e, he⟩ := faceClosure_linear B s hB
  rw [← he, Category.assoc, projectiveFaceMap_over]
  infer_instance

/-- Inside the given block the scheme-theoretic closure cuts out exactly the
original quotient by the selected face equations. -/
theorem faceClosure_pullback (B : MvPolynomial (Index t c) K) (s : Fin c → Option Bool) :
    IsPullback (closedFaceInclusion B s) (embeddedFace B s).toImage
      (blockProjectiveInclusion B) (embeddedFace B s).imageι :=
  image_over_open _ _

/-- Each compatible face has a dense open immersion into its proper
scheme-theoretic closure in the single ambient projective space of the block. -/
theorem faceClosure_proper (B : MvPolynomial (Index t c) K) (s : Fin c → Option Bool) :
    IsOpenImmersion (embeddedFace B s).toImage ∧ IsDominant (embeddedFace B s).toImage ∧
      IsClosedImmersion (embeddedFace B s).imageι ∧
      IsProper ((embeddedFace B s).imageι ≫ structureMap (Option (Index t c)) K) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end
end BinomialPowerSums.RelativeTopDeRham
