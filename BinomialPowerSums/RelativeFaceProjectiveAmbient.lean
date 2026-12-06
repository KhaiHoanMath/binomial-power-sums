import BinomialPowerSums.ProjectivePolynomialSpace
import BinomialPowerSums.RelativeFaceSmooth

/-! # Projective ambient spaces for the open block and its coordinate faces

Each affine block, including each compatible intersection of its cube faces,
is a principal open in affine space. Its inclusion in projective space is an
open immersion over the parameter field.
-/

namespace BinomialPowerSums.RelativeTopDeRham

open MvPolynomial AlgebraicGeometry CategoryTheory ProjectivePolynomialChart
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {t c : ℕ}

/-- The projective space obtained by adding one homogeneous coordinate. -/
abbrev ambient (σ : Type) (K : Type) [Field K] := projectiveSpace (Option σ) K

private def affineIndices (σ : Type) : {j : Option σ // j ≠ none} ≃ σ where
  toFun j := j.val.get (Option.isSome_iff_ne_none.mpr j.property)
  invFun j := ⟨some j, Option.some_ne_none _⟩
  left_inv j := by rcases j with ⟨_ | j,h⟩ <;> simp_all
  right_inv j := rfl

private def renameChart (σ : Type) (K : Type) [Field K] :
    Coords K (none : Option σ) ≃ₐ[K] MvPolynomial σ K :=
  MvPolynomial.renameEquiv K (affineIndices σ)

/-- The standard affine-space chart in projective space. -/
def affineInclusion (σ K : Type) [Field K] : Spec (.of (MvPolynomial σ K)) ⟶ ambient σ K :=
  Spec.map (renameChart σ K).toRingEquiv.toCommRingCatIso.hom ≫ chartInclusion _ K none

instance (σ K : Type) [Field K] : IsOpenImmersion (affineInclusion σ K) := by
  unfold affineInclusion
  infer_instance

theorem affineInclusion_over (σ K : Type) [Field K] :
    affineInclusion σ K ≫ structureMap (Option σ) K =
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial σ K))) := by
  rw [affineInclusion, Category.assoc, structureOnChart, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (renameChart σ K).commutes

/-- Coordinates on the projective chart with the extra coordinate as pivot. -/
def affineChartEquiv (σ K : Type) [Field K] :
    Chart K (none : Option σ) ≃+* MvPolynomial σ K :=
  (chartEquiv K none).trans (renameChart σ K).toRingEquiv

/-- Specialize the homogenizing coordinate to one. -/
def atUnitPivot (σ K : Type) [Field K] :
    MvPolynomial (Option σ) K →+* MvPolynomial σ K :=
  eval₂Hom C (fun | none => 1 | some i => X i)

theorem affineChartEquiv_mk {σ : Type} (n : ℕ) (p : MvPolynomial (Option σ) K)
    (hp : p ∈ Grading (Option σ) K (n • (1 : ℕ))) :
    affineChartEquiv σ K (HomogeneousLocalization.Away.mk _ (isHomogeneous_X K none) n p hp) =
      atUnitPivot σ K p := by
  change renameChart σ K (chartEquiv K none _) = _
  rw [chartEquiv_mk]
  classical
  let e := eval₂Hom (C : K →+* Coords K (none : Option σ))
    (fun j ↦ @dite _ (j = none) (Classical.propDecidable _) (fun _ ↦ 1) (fun h ↦ X ⟨j,h⟩))
  have he : (renameChart σ K).toRingHom.comp e = atUnitPivot σ K := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [e, atUnitPivot, renameChart]
    · rintro (_ | j)
      · simp [e, atUnitPivot]
      · simp [e, atUnitPivot, renameChart, affineIndices]
  exact DFunLike.congr_fun he p

theorem affineInclusion_coordinates (σ K : Type) [Field K] :
    affineInclusion σ K = Spec.map (affineChartEquiv σ K).toCommRingCatIso.hom ≫
      Proj.awayι (Grading (Option σ) K) (X none) (isHomogeneous_X K none) one_pos := by
  rw [affineInclusion, chartInclusion, ← Category.assoc, ← Spec.map_comp]
  rfl

/-- The affine principal open of a polynomial maps into the projective chart
with pivot equal to the extra homogeneous coordinate. -/
def principalOpenInclusion {σ : Type} (p : MvPolynomial σ K) :
    Spec (.of (Localization.Away p)) ⟶ ambient σ K :=
  Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away p))) ≫
    affineInclusion σ K

instance {σ : Type} (p : MvPolynomial σ K) : IsOpenImmersion (principalOpenInclusion p) := by
  unfold principalOpenInclusion
  infer_instance

/-- A nonempty principal open is dense in this projective ambient. -/
theorem principalOpenInclusion_isDominant {σ : Type} {p : MvPolynomial σ K} (hp : p ≠ 0) :
    IsDominant (principalOpenInclusion p) := by
  let : IsDomain (Localization.Away p) := Localization.Away.isDomain hp
  exact ⟨(principalOpenInclusion p).opensRange.isOpen.dense (Set.range_nonempty _)⟩

/-- The inclusion is a map over `Spec K`. -/
theorem principalOpenInclusion_over {σ : Type} (p : MvPolynomial σ K) :
    principalOpenInclusion p ≫ structureMap (Option σ) K =
      Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away p))) := by
  simp only [principalOpenInclusion, Category.assoc, affineInclusion_over, ← Spec.map_comp]
  congr 1

/-- The open torus-cube block embeds into a smooth proper scheme over the parameter field. -/
def blockProjectiveInclusion (B : MvPolynomial (Index t c) K) :
    Spec (.of (OpenRing B)) ⟶ ambient (Index t c) K :=
  principalOpenInclusion (polarPolynomial B)

instance (B : MvPolynomial (Index t c) K) : IsOpenImmersion (blockProjectiveInclusion B) :=
  inferInstanceAs (IsOpenImmersion (principalOpenInclusion (polarPolynomial B)))

/-- The actual quotient defining a compatible face embeds into projective
space in its free coordinates. -/
def faceProjectiveInclusion (B : MvPolynomial (Index t c) K) (s : Fin c → Option Bool) :
    Spec (.of (OpenRing B ⧸ faceIdeal B (selectedFaces s))) ⟶ ambient (FreeIndex t s) K :=
  Spec.map (openFaceEquiv B s).toRingEquiv.toCommRingCatIso.inv ≫
    principalOpenInclusion (restrictPolynomial s (polarPolynomial B))

instance (B : MvPolynomial (Index t c) K) (s : Fin c → Option Bool) :
    IsOpenImmersion (faceProjectiveInclusion B s) := by
  unfold faceProjectiveInclusion
  infer_instance

theorem faceProjectiveInclusion_over (B : MvPolynomial (Index t c) K) (s : Fin c → Option Bool) :
    faceProjectiveInclusion B s ≫ structureMap (Option (FreeIndex t s)) K =
      Spec.map (CommRingCat.ofHom (algebraMap K (OpenRing B ⧸ faceIdeal B (selectedFaces s)))) := by
  rw [faceProjectiveInclusion, Category.assoc, principalOpenInclusion_over, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext ((openFaceEquiv B s).symm.commutes)

/-- A nonzero block denominator gives a smooth proper compactification. -/
theorem block_smoothProperCompactification (B : MvPolynomial (Index t c) K) (hB : B ≠ 0) :
    IsOpenImmersion (blockProjectiveInclusion B) ∧ IsDominant (blockProjectiveInclusion B) ∧
    Smooth (structureMap (Option (Index t c)) K) ∧ IsProper (structureMap (Option (Index t c)) K) ∧
    blockProjectiveInclusion B ≫ structureMap (Option (Index t c)) K =
      Spec.map (CommRingCat.ofHom (algebraMap K (OpenRing B))) := by
  exact ⟨inferInstance, principalOpenInclusion_isDominant (p := polarPolynomial B)
    (mul_ne_zero hB (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ MvPolynomial.X_ne_zero _)),
    inferInstance, inferInstance, principalOpenInclusion_over _⟩

/-- A compatible face whose denominator is not identically zero has a smooth
proper compactification in the projective space on its free coordinates. -/
theorem face_smoothProperCompactification (B : MvPolynomial (Index t c) K) (s : Fin c → Option Bool)
    (hB : restrictPolynomial s B ≠ 0) :
    IsOpenImmersion (faceProjectiveInclusion B s) ∧ IsDominant (faceProjectiveInclusion B s) ∧
    Smooth (structureMap (Option (FreeIndex t s)) K) ∧
    IsProper (structureMap (Option (FreeIndex t s)) K) ∧
    faceProjectiveInclusion B s ≫ structureMap (Option (FreeIndex t s)) K =
      Spec.map (CommRingCat.ofHom (algebraMap K (OpenRing B ⧸ faceIdeal B (selectedFaces s)))) := by
  have hp : restrictPolynomial s (polarPolynomial B) ≠ 0 := by
    simp only [polarPolynomial, map_mul, map_prod]
    apply mul_ne_zero hB
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by simp [restrictPolynomial, faceVariables]
  have := principalOpenInclusion_isDominant hp
  refine ⟨inferInstance, ?_, inferInstance, inferInstance, faceProjectiveInclusion_over B s⟩
  unfold faceProjectiveInclusion
  infer_instance

end
end BinomialPowerSums.RelativeTopDeRham
