import BinomialPowerSums.DivisorialOpenSequence
import BinomialPowerSums.DivisorialWeightConnections
import BinomialPowerSums.DivisorialRingAdjoint
import BinomialPowerSums.VectorSheafImageKatzOda
import BinomialPowerSums.FaceKatzOdaDirect
import BinomialPowerSums.DivisorialOpenImage

/-! # Horizontal comparison with the affine face

Pass to cohomology in the map of Katz–Oda sequences for the open
immersion. The affine frame makes the pushed sequence exact, and
separatedness ensures that the ordinary direct image on relative forms
computes the derived one.
-/

namespace BinomialPowerSums.DivisorialLog.RingComplex
open CategoryTheory AlgebraicGeometry TopologicalSpace UniversalExterior SchemeForms
open RelativePeriodAlgebra PeriodSubquotient VectorSheafScalars VectorSheafImage
open RelativeTopDeRham FaceStratumDeRham
noncomputable section
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
attribute [local instance] HasDerivedCategory.standard rationalParameter

variable {X Y : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j] (p : X ⟶ Spec (.of K))
  (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted p j.opensRange V)) (q : ℤ)

private theorem scalarModel_eq (b : Option ℕ) :
    scalarModelIso q (relativeIso (regularAlgebras p) j.opensRange b) =
      relativeHyperIso (regularAlgebras p) j.opensRange b q := by
  apply Iso.ext
  rw [relativeHyperIso_fac, relativeBaseIso_eq]
  rfl

open ParameterCotangent DerivedOpenDirectImage in
/-- The adjoint followed by direct image comparison is horizontal whenever
the ordinary direct image of the Katz–Oda sequence is exact. -/
theorem open_horizontal [Smooth (j ≫ p)] (b : Option ℕ)
    (hL : ((katzOdaSequence (regularAlgebras (j ≫ p))).map
      ((direct ℚ j.base).mapHomologicalComplex (.up ℕ))).ShortExact) :
    (ringConnection p j.opensRange h q b).Horizontal (gaussManinConnection (j ≫ p) q)
      (onGroups j.base q (adjoint j K p b)).hom := by
  refine katzOda_horizontal j.base q (adjoint j K p b)
    (relativeIso (regularAlgebras p) j.opensRange b) (katzOdaSequence_shortExact (j ≫ p))
    (sequence_shortExact p j.opensRange b h) hL (openSequenceMap j p b)
    (openSequenceMap_delay j p b) (openSequenceMap_quotient j p b) _ ?_
  intro x
  rw [scalarModel_eq j p q b]
  let R := regularAlgebras p
  let e := RingComplex.relativeHyperIso R j.opensRange b q
  let d := boundaryOfExact R j.opensRange b (sequence_shortExact p j.opensRange b h) q
  exact ConcreteCategory.congr_hom e.inv_hom_id (d (e.hom x))


/-- A horizontal identification with the cohomology on the open. -/
def adjointHyperIso (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted p j.opensRange V))
    [IsIso (AffineDirectImage.comparison j.base (sheafDeRhamComplex (j ≫ p)))] :
    hypercohomology (sheafComplex (regularAlgebras p) j.opensRange none) q ≅
      hypercohomology (sheafDeRhamComplex (j ≫ p)) q := by
  have := adjoint_quasiIso j K p h
  exact hypercohomologyIso (adjoint j K p none) q ≪≫
    VectorSheafImage.hyperIso K j.base q (sheafDeRhamComplex (j ≫ p))

variable {t c : ℕ} (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))

open ParameterCotangent in
/-- Transfer a Serre property from the full logarithmic lattice to the
ordinary Gauss–Manin connection on the affine face. -/
theorem open_property [IsSeparated p] (i : Spec (.of (FaceRing B E)) ⟶ X) [IsOpenImmersion i]
    (hi : i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K (FaceRing B E))))
    [Smooth (i ≫ p)]
    (hU : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted p i.opensRange V))
    {P : DifferentialProperty.{0,0} K} (hP : SerreClosed P)
    (hl : P (logConnection p i.opensRange hU q)) :
    P (gaussManinConnection (i ≫ p) q) := by
  let e := openFaceComplexIso p B E i hi
  let e' : AffineDirectImage.bounded (sheafDeRhamComplex (i ≫ p)) ≅
      AffineDirectImage.bounded (stratumSheafComplex B E) :=
    ObjectProperty.isoMk _ ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso e)
  have : IsIso (AffineDirectImage.comparison i.base (sheafDeRhamComplex (i ≫ p))) :=
    (NatTrans.isIso_app_iff_of_iso
      (AffineDirectImage.image («K» := K) i.base).rightDerivedFunctorPlusUnit
      ((HomotopyCategory.Plus.quotient _).mapIso e')).mpr
        (AffineDirectImage.isIso_stratum_directImage_over_affine B E i p)
  let f := adjointHyperIso i p q hU
  refine hP.equiv (ringConnection p i.opensRange hU q none) _ f.toLinearEquiv
    (open_horizontal i p hU q none (faceKatzOda_direct_shortExact B E p i hi)) ?_
  let g := ((hyperFunctor K X q).mapIso (fullIso p i.opensRange hU)).toLinearEquiv
  refine hP.equiv _ _ g.symm ?_ hl
  intro x
  apply g.injective
  change g (g.symm ((logConnection p i.opensRange hU q).deriv x)) =
    g ((ringConnection p i.opensRange hU q none).deriv (g.symm x))
  rw [g.apply_symm_apply]
  exact (congrArg (logConnection p i.opensRange hU q).deriv (g.apply_symm_apply x).symm).trans
    (fullIso_horizontal p i.opensRange hU q (g.symm x)).symm

end
end BinomialPowerSums.DivisorialLog.RingComplex
