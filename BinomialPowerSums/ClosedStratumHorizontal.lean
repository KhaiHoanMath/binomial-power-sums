import BinomialPowerSums.ClosedStratumSequence
import BinomialPowerSums.ClosedStratumResidueGroups
import BinomialPowerSums.VectorSheafImageKatzOda

/-! # Gauss–Manin differentiation on the closed summands

The comparison to each direct-image summand of the residue target
intertwines the connecting endomorphism with Gauss–Manin differentiation
on the closed scheme. Consequently the product comparison is horizontal
one component at a time.
-/

namespace BinomialPowerSums.ClosedForms
open CategoryTheory AlgebraicGeometry DivisorialLog UniversalExterior
open ParameterCotangent RelativePeriodAlgebra PeriodSubquotient
open DerivedOpenDirectImage HypercohomologyExact VectorSheafImage VectorSheafScalars
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) (I : X.IdealSheafData) (q : ℤ)

private abbrev ring := SchemeForms.regularAlgebras (I.subschemeι ≫ p)
private abbrev rationalMap :=
  (hyperFunctor ℚ (TopCat.of X) q).map (sequenceIso p I).hom.τ₃ ≫
    (hyperComparison ℚ I.subschemeι.base q).app (relativeOverBase (k := ℚ) (ring p I))

private abbrev toQ :=
  restrictHyperIso ℚ K (TopCat.of X) q (ClosedForms.directComplex p I)

/-- Agreement between the direct-image comparison on K-cohomology
and the comparison for the relative term of the rational sequence. -/
theorem direct_relative (x : hypercohomology (lowerComplex p I) q) :
    (relativeHyperIso (ring p I) q).hom
      ((ClosedForms.directHypercohomologyIso p I q).hom ((toQ p I q).inv x)) =
        rationalMap p I q x := by
  let H := hyperFunctor K (TopCat.of X) q
  let A := ClosedForms.directComplex p I
  let e := relativeHyperIso (ring p I) q
  let s := toQ p I q
  let L := (restrictVectorSheaves ℚ K (TopCat.of X)).mapHomologicalComplex (.up ℕ)
  let R := ModuleCat.restrictScalars.{0} (algebraMap ℚ K)
  have h := lowerMap_groups I.subschemeι.base q (A := A) (V := ring p I) (𝟙 A)
  unfold onGroups onBaseGroups lowerMap at h
  erw [H.map_id A, Category.id_comp, L.map_id A, Category.id_comp] at h
  have he : R.map (ClosedForms.directHypercohomologyIso p I q).hom ≫ e.hom =
      s.hom ≫ rationalMap p I q := h
  exact (ConcreteCategory.congr_hom he (s.inv x)).trans
    (ConcreteCategory.congr_hom (s.inv_hom_id_assoc (rationalMap p I q)) x)

private theorem deriv_of_scalar {M : ModuleCat.{0} K} {N P : ModuleCat.{0} ℚ}
    (e : (ModuleCat.restrictScalars.{0} (algebraMap ℚ K)).obj M ≅ P)
    (i : N → M) (a : N ⟶ P) (d : N ⟶ N) (b : P ⟶ P)
    (he : ∀ x, e.hom (i x) = a x) (hn : d ≫ a = a ≫ b)
    (D : Connection K M) (hD : ∀ x, D.deriv x = e.inv (b (e.hom x))) (x : N) :
    i (d x) = D.deriv (i x) := by
  have h : e.hom (i (d x)) = b (e.hom (i x)) := by
    rw [he, he]
    exact ConcreteCategory.congr_hom hn x
  exact (ConcreteCategory.congr_hom e.hom_inv_id (i (d x))).symm.trans
    ((congrArg (fun t => e.inv t) h).trans (hD (i x)).symm)

private theorem direct_boundary [Smooth (I.subschemeι ≫ p)] :
    boundary (DerivedOpenDirectImage.sections ℚ (TopCat.of X)) q (sequence_shortExact p I)
        (shiftDelayIso (lowerComplex p I)) ≫ rationalMap p I q =
      rationalMap p I q ≫ katzOdaBoundary (I.subschemeι ≫ p) q :=
  closed_delay_comparison ℚ I.subschemeι.base q I.subschemeι.isClosedEmbedding
    (katzOdaSequence_shortExact (I.subschemeι ≫ p)) (sequence_shortExact p I)
    (sequenceIso p I).hom (sequenceIso_shift p I)

/-- Comparison of the closed sequence's connecting operation with
Gauss–Manin differentiation on the original smooth stratum. -/
theorem direct_deriv [Smooth (I.subschemeι ≫ p)] (x : hypercohomology (lowerComplex p I) q) :
    (ClosedForms.directHypercohomologyIso p I q).hom
      ((restrictHyperIso ℚ K (TopCat.of X) q (ClosedForms.directComplex p I)).inv
        (boundary (DerivedOpenDirectImage.sections ℚ (TopCat.of X)) q (sequence_shortExact p I)
          (shiftDelayIso (lowerComplex p I)) x)) =
      (gaussManinConnection (I.subschemeι ≫ p) q).deriv
        ((ClosedForms.directHypercohomologyIso p I q).hom
          ((restrictHyperIso ℚ K (TopCat.of X) q (ClosedForms.directComplex p I)).inv x)) := by
  exact deriv_of_scalar (relativeHyperIso (ring p I) q)
    (fun y => (ClosedForms.directHypercohomologyIso p I q).hom ((toQ p I q).inv y))
    (rationalMap p I q)
    (boundary (DerivedOpenDirectImage.sections ℚ (TopCat.of X)) q (sequence_shortExact p I)
      (shiftDelayIso (lowerComplex p I))) (katzOdaBoundary (I.subschemeι ≫ p) q)
    (direct_relative p I q) (direct_boundary p I q)
    (gaussManinConnection (I.subschemeι ≫ p) q) (gaussManinConnection_apply (I.subschemeι ≫ p) q) x

variable {ι : Type} [Finite ι] (J : ι → X.IdealSheafData)

/-- The comparison with the product of de Rham cohomology groups carries
a connection to componentwise differentiation as soon as this is true
for each individual projected map. -/
theorem family_deriv [∀ i, Smooth ((J i).subschemeι ≫ p)]
    (D : Connection K (hypercohomology (familyComplex p J) q))
    (h : ∀ i, D.Horizontal (gaussManinConnection ((J i).subschemeι ≫ p) q)
      (familyFactor p J q i).hom)
    (x : hypercohomology (familyComplex p J) q) (i : ι) :
    (familyHypercohomologyIso p J q).hom (D.deriv x) i =
      (gaussManinConnection ((J i).subschemeι ≫ p) q).deriv
        ((familyHypercohomologyIso p J q).hom x i) := by
  rw [familyHypercohomologyIso_apply, familyHypercohomologyIso_apply]
  exact h i x

end
end BinomialPowerSums.ClosedForms
