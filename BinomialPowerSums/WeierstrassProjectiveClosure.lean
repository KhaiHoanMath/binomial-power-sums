import BinomialPowerSums.RelativeFaceProjectiveAmbient
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Noetherian

/-! # A proper scheme containing the affine Weierstrass cubic

Take the scheme-theoretic closure of the affine Weierstrass equation in its
usual projective plane. The affine coordinate ring is mathlib's
`WeierstrassCurve.Affine.CoordinateRing`. The canonical map from its spectrum
is a dominant open immersion.
-/

namespace BinomialPowerSums.WeierstrassProjectiveClosure

open AlgebraicGeometry CategoryTheory MvPolynomial RelativeTopDeRham ProjectivePolynomialChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] (W : WeierstrassCurve k)

/-- Identify the two affine plane variables with the variables of the
iterated polynomial ring used for the Weierstrass equation. -/
private def planeCoordinates (k : Type) [Field k] :
    MvPolynomial (Fin 2) k ≃ₐ[k] Polynomial (Polynomial k) :=
  (MvPolynomial.finSuccEquiv k 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1)))

private def planeQuotient : MvPolynomial (Fin 2) k →+* W.toAffine.CoordinateRing :=
  (AdjoinRoot.mk W.toAffine.polynomial).comp (planeCoordinates k).toRingEquiv.toRingHom

private lemma surjective_planeQuotient : Function.Surjective (planeQuotient W) :=
  (AdjoinRoot.mk_surjective (g := W.toAffine.polynomial)).comp (planeCoordinates k).surjective

/-- The affine Weierstrass curve in the projective plane. -/
def planeMap : Spec (.of W.toAffine.CoordinateRing) ⟶ ambient (Fin 2) k :=
  Spec.map (CommRingCat.ofHom (planeQuotient W)) ≫ affineInclusion (Fin 2) k

instance : IsImmersion (planeMap W) := by
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (planeQuotient W))) :=
    IsClosedImmersion.spec_of_surjective _ (surjective_planeQuotient W)
  unfold planeMap
  infer_instance

instance : QuasiCompact (planeMap W) := by
  apply quasiCompact_of_noetherianSpace_source

/-- The scheme-theoretic closure of the affine equation in the projective plane. -/
abbrev projectiveModel := (planeMap W).image

/-- The structural map of the projective model. -/
def toBase : projectiveModel W ⟶ Spec (.of k) :=
  (planeMap W).imageι ≫ structureMap (Option (Fin 2)) k

instance : IsProper (toBase W) := by unfold toBase; infer_instance

/-- The affine Weierstrass scheme is a dense open subscheme of the proper model. -/
theorem compactification :
    IsOpenImmersion (planeMap W).toImage ∧ IsDominant (planeMap W).toImage ∧
    IsProper (toBase W) ∧ (planeMap W).toImage ≫ toBase W =
      Spec.map (CommRingCat.ofHom (algebraMap k W.toAffine.CoordinateRing)) := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  rw [toBase, ← Category.assoc, Scheme.Hom.toImage_imageι, planeMap, Category.assoc,
    affineInclusion_over, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change AdjoinRoot.mk W.toAffine.polynomial
    (planeCoordinates k (algebraMap k (MvPolynomial (Fin 2) k) a)) = _
  rw [AlgEquiv.commutes]
  rfl

/-- Over every field extension the homogeneous Weierstrass equation has
nonvanishing gradient at each of its projective points, including the point
at infinity. -/
theorem projective_nonsingular [W.IsElliptic] (L : Type*) [Field L] [Algebra k L]
    (P : Fin 3 → L) (hn : P ≠ 0)
    (he : (W.map (algebraMap k L)).toProjective.Equation P) :
    (W.map (algebraMap k L)).toProjective.Nonsingular P := by
  let V := (W.map (algebraMap k L)).toProjective
  change V.Nonsingular P
  by_cases hz : P 2 = 0
  · have hx : P 0 = 0 := WeierstrassCurve.Projective.X_eq_zero_of_Z_eq_zero he hz
    have hy : P 1 ≠ 0 := by
      intro h
      apply hn
      funext i
      fin_cases i <;> assumption
    exact (WeierstrassCurve.Projective.nonsingular_of_Z_eq_zero hz).mpr
      ⟨he, Or.inr (by simpa [hx] using pow_ne_zero 2 hy)⟩
  · apply (WeierstrassCurve.Projective.nonsingular_of_Z_ne_zero hz).mpr
    apply WeierstrassCurve.Affine.equation_iff_nonsingular.mp
    exact (WeierstrassCurve.Projective.equation_of_Z_ne_zero hz).mp he

/-- Every homogeneous prime on the cubic lies in a basic projective open
on which one of its three partial derivatives is nonzero. -/
theorem cubic_jacobian_cover [W.IsElliptic] (p : projectiveSpace (Fin 3) k)
    (he : W.toProjective.polynomial ∈ p.asHomogeneousIdeal) :
    W.toProjective.polynomialX ∉ p.asHomogeneousIdeal ∨
      W.toProjective.polynomialY ∉ p.asHomogeneousIdeal ∨
      W.toProjective.polynomialZ ∉ p.asHomogeneousIdeal := by
  let I := p.asHomogeneousIdeal.toIdeal
  let Q := MvPolynomial (Fin 3) k ⧸ I
  let L := FractionRing Q
  let φ : MvPolynomial (Fin 3) k →+* L := (algebraMap Q L).comp (Ideal.Quotient.mk I)
  let : Algebra k L := (φ.comp C).toAlgebra
  let P : Fin 3 → L := fun i ↦ φ (X i)
  have hφ (f : MvPolynomial (Fin 3) k) : φ f = 0 ↔ f ∈ p.asHomogeneousIdeal := by
    change algebraMap Q L (Ideal.Quotient.mk I f) = 0 ↔ f ∈ I
    rw [map_eq_zero_iff _ (IsFractionRing.injective Q L), Ideal.Quotient.eq_zero_iff_mem]
  have hP : P ≠ 0 := by
    intro h
    have ht : p ∈ ⨆ i : Fin 3, Proj.basicOpen (Grading (Fin 3) k) (X i) := by
      rw [iSup_coordinateOpens]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp ht
    exact hi ((hφ _).mp (congrFun h i))
  have heval (f : MvPolynomial (Fin 3) k) : eval P (MvPolynomial.map (algebraMap k L) f) = φ f := by
    rw [eval_map]
    have hm : eval₂Hom (algebraMap k L) P = φ := by
      apply MvPolynomial.ringHom_ext
      · intro r
        rw [eval₂Hom_C]
        rfl
      · simp [P]
    exact DFunLike.congr_fun hm f
  have hE : (W.map (algebraMap k L)).toProjective.Equation P := by
    change eval P ((W.toProjective.map (algebraMap k L)).polynomial) = 0
    rw [WeierstrassCurve.Projective.map_polynomial, heval]
    exact (hφ _).mpr he
  have hJ := (projective_nonsingular W L P hP hE).2
  change eval P ((W.toProjective.map (algebraMap k L)).polynomialX) ≠ 0 ∨
    eval P ((W.toProjective.map (algebraMap k L)).polynomialY) ≠ 0 ∨
    eval P ((W.toProjective.map (algebraMap k L)).polynomialZ) ≠ 0 at hJ
  simpa only [WeierstrassCurve.Projective.map_polynomialX,
    WeierstrassCurve.Projective.map_polynomialY, WeierstrassCurve.Projective.map_polynomialZ,
    heval, ne_eq, hφ] using hJ

/-- On the affine Weierstrass coordinate ring the partial derivatives generate
the unit ideal. Thus their principal opens cover the entire affine curve. -/
theorem affine_jacobian_span [W.IsElliptic] :
    let mk := AdjoinRoot.mk W.toAffine.polynomial
    Ideal.span {mk W.toAffine.polynomialX, mk W.toAffine.polynomialY} = ⊤ := by
  let A := W.toAffine.CoordinateRing
  let mk := AdjoinRoot.mk W.toAffine.polynomial
  let I : Ideal A := Ideal.span {mk W.toAffine.polynomialX, mk W.toAffine.polynomialY}
  change I = ⊤
  by_contra h
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal I h
  let L := A ⧸ m
  let : Field L := Ideal.Quotient.field m
  let φ : Polynomial (Polynomial k) →+* L := (Ideal.Quotient.mk m).comp mk
  let ι : k →+* L := φ.comp (Polynomial.C.comp Polynomial.C)
  let V := (W.map ι).toAffine
  let x : L := φ (Polynomial.C Polynomial.X)
  let y : L := φ Polynomial.X
  have heval (f : Polynomial (Polynomial k)) :
      (f.map (Polynomial.mapRingHom ι)).evalEval x y = φ f := by
    let E := (Polynomial.evalEvalRingHom x y).comp
      (Polynomial.mapRingHom (Polynomial.mapRingHom ι))
    have he : E = φ := by
      apply Polynomial.ringHom_ext
      · intro b
        have hr : E.comp Polynomial.C = φ.comp Polynomial.C := by
          apply Polynomial.ringHom_ext
          · intro r
            simp [E, ι]
          · simp [E, x]
        exact DFunLike.congr_fun hr b
      · simp [E, y]
    exact DFunLike.congr_fun he f
  have hE : V.Equation x y := by
    change ((W.toAffine.map ι).polynomial).evalEval x y = 0
    rw [WeierstrassCurve.Affine.map_polynomial, heval]
    change Ideal.Quotient.mk m (AdjoinRoot.mk W.toAffine.polynomial W.toAffine.polynomial) = 0
    rw [AdjoinRoot.mk_self, map_zero]
  have hs := (WeierstrassCurve.Affine.equation_iff_nonsingular.mp hE).2
  change ((W.toAffine.map ι).polynomialX).evalEval x y ≠ 0 ∨
    ((W.toAffine.map ι).polynomialY).evalEval x y ≠ 0 at hs
  rw [WeierstrassCurve.Affine.map_polynomialX, WeierstrassCurve.Affine.map_polynomialY,
    heval, heval] at hs
  exact hs.elim (fun h ↦ h (Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (Set.mem_insert _ _)))))
    (fun h ↦ h (Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))))))

end
end BinomialPowerSums.WeierstrassProjectiveClosure
