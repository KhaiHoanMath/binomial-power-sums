import BinomialPowerSums.CubicalCompactification

/-! # The period blocks in the product of projective lines

The affine variables of a block give the factors of its projective model.
Specializing a compatible set of faces leaves precisely the free variables.
Both inclusions use the actual coordinate rings of the period construction.
-/

namespace BinomialPowerSums.ProjectiveCube
open AlgebraicGeometry CategoryTheory RelativeTopDeRham MvPolynomial
noncomputable section
variable {k : Type} [Field k] {t c : ℕ}
set_option backward.isDefEq.respectTransparency false

/-- The compactification chart of a polar open in its torus and cube coordinates. -/
def blockInclusion (B : MvPolynomial (Index t c) k) :
    Spec (.of (OpenRing B)) ⟶ (model k (t+c)).variety :=
  principalInclusion k finSumFinEquiv.symm (polarPolynomial B)

theorem block_compactification (B : MvPolynomial (Index t c) k) (hB : B ≠ 0) :
    IsOpenImmersion (blockInclusion B) ∧ IsDominant (blockInclusion B) ∧
    Smooth (model k (t+c)).toBase ∧ IsProper (model k (t+c)).toBase ∧
    blockInclusion B ≫ (model k (t+c)).toBase =
      Spec.map (CommRingCat.ofHom (algebraMap k (OpenRing B))) := by
  unfold blockInclusion
  exact ⟨inferInstance, dominant_principalInclusion _ _
    (mul_ne_zero hB (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_ne_zero _)),
    inferInstance, inferInstance, principalInclusion_over ..⟩

/-- The compactification chart of a nonempty intersection in its free coordinates. -/
def stratumInclusion (B : MvPolynomial (Index t c) k) (v : Fin c → Option Bool) :
    Spec (.of (OpenRing B ⧸ faceIdeal B (selectedFaces v))) ⟶
      (model k (Fintype.card (FreeIndex t v))).variety :=
  Spec.map (openFaceEquiv B v).toRingEquiv.toCommRingCatIso.inv ≫
    principalInclusion k (Fintype.equivFin (FreeIndex t v)).symm
      (restrictPolynomial v (polarPolynomial B))

theorem stratum_compactification (B : MvPolynomial (Index t c) k) (v : Fin c → Option Bool)
    (hB : restrictPolynomial v B ≠ 0) :
    IsOpenImmersion (stratumInclusion B v) ∧ IsDominant (stratumInclusion B v) ∧
    Smooth (model k (Fintype.card (FreeIndex t v))).toBase ∧
    IsProper (model k (Fintype.card (FreeIndex t v))).toBase ∧
    stratumInclusion B v ≫ (model k _).toBase =
      Spec.map (CommRingCat.ofHom (algebraMap k (OpenRing B ⧸ faceIdeal B (selectedFaces v)))) := by
  have hp : restrictPolynomial v (polarPolynomial B) ≠ 0 := by
    simp only [polarPolynomial, map_mul, map_prod]
    exact mul_ne_zero hB (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by simp [restrictPolynomial, faceVariables])
  have := dominant_principalInclusion k (Fintype.equivFin (FreeIndex t v)).symm hp
  unfold stratumInclusion
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [Category.assoc, principalInclusion_over, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (openFaceEquiv B v).symm.commutes

end
end BinomialPowerSums.ProjectiveCube
