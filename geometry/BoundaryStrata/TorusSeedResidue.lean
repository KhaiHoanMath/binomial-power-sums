import BoundaryStrata.TorusPolarResidue
import BinomialPowerSums.TorusSeedCohomology
import BinomialPowerSums.TorusSignedSeedCoordinates
import BinomialPowerSums.DivisorialOpenConnection

/-! # The actual seed constituent and the original polar residue

The explicit period coordinate isomorphisms give open immersions onto
the literal polar complements of the original torus. The intrinsic
Katz--Oda comparison then carries the seed constituents to the actual
logarithmic connection. The first residue yields degree `r-2` on the
literal hypersurface, unless the constituent comes from the ambient torus.
-/

namespace BinomialPowerSums.TorusSeedResidue
open AlgebraicGeometry CategoryTheory Scheme TopologicalSpace
open TorusHypersurface RelativeTopDeRham FaceStratumDeRham TorusBlockCohomology
open PeriodSubquotient ParameterCotangent RelativePeriodAlgebra UniversalExterior DivisorialLog
open HarmonicPeriods HarmonicPeriods.SignedBlockCoordinates TorusSeedPeriod
noncomputable section
local notation "K" => RatFunc ℚ
local notation "e₀" => (0 : (Bool × ℕ) →₀ ℕ)
attribute [local instance] HasDerivedCategory.standard rationalParameter smooth_faceStructure
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000

variable (d : ℕ) (s : Torus d)

private abbrev equation := GenericHypersurface.equationPolynomial (Torus d) s
private abbrev OpenRing := Localization.Away (equation d s)

/-- The original complement is precisely the principal open of its literal equation. -/
theorem polarComplement_eq_basicOpen :
    polarComplement d s=PrimeSpectrum.basicOpen (equation d s) := by
  have hs : ((polarDivisor d s).support : Set (Spec (.of (Ambient d)))) =
      PrimeSpectrum.zeroLocus {equation d s} := by
    rw [polarDivisor,Scheme.Hom.support_ker]
    change closure (Set.range (PrimeSpectrum.comap
      (Ideal.Quotient.mk (GenericHypersurface.equationIdeal (Torus d) s)))) = _
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker,GenericHypersurface.equationIdeal,PrimeSpectrum.zeroLocus_span,
      (PrimeSpectrum.isClosed_zeroLocus _).closure_eq]
  apply Opens.ext
  change (((polarDivisor d s).support : Set (Spec (.of (Ambient d))))ᶜ)=_
  rw [hs,PrimeSpectrum.basicOpen_eq_zeroLocus_compl]

/-- An algebra presentation of the literal localization gives its actual
open immersion into the original scalar-extended torus. -/
def chart {R : Type} [CommRing R] [Algebra K R] (e : OpenRing d s ≃ₐ[K] R) :
    Spec (.of R) ⟶ Spec (.of (Ambient d)) :=
  Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (Ambient d) (OpenRing d s)))

instance chart_open {R : Type} [CommRing R] [Algebra K R]
    (e : OpenRing d s ≃ₐ[K] R) : IsOpenImmersion (chart d s e) := by
  have : IsIso (CommRingCat.ofHom e.toRingHom) :=
    inferInstanceAs (IsIso e.toRingEquiv.toCommRingCatIso.hom)
  unfold chart
  infer_instance

theorem chart_range {R : Type} [CommRing R] [Algebra K R]
    (e : OpenRing d s ≃ₐ[K] R) : (chart d s e).opensRange=polarComplement d s := by
  have : IsIso (CommRingCat.ofHom e.toRingHom) :=
    inferInstanceAs (IsIso e.toRingEquiv.toCommRingCatIso.hom)
  dsimp only [chart]
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  exact (Scheme.Hom.opensRange_localizationAway (R := .of (Ambient d))
    (equation d s)).trans (polarComplement_eq_basicOpen d s).symm

/-- The chart preserves the original parameter-field structure map. -/
theorem chart_over {R : Type} [CommRing R] [Algebra K R]
    (e : OpenRing d s ≃ₐ[K] R) : chart d s e ≫ ambientMap d =
      Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
  rw [chart,ambientMap,Category.assoc,← Spec.map_comp,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change e (algebraMap (Ambient d) (OpenRing d s) (algebraMap K (Ambient d) a)) =
    algebraMap K R a
  rw [← IsScalarTower.algebraMap_apply K (Ambient d) (OpenRing d s)]
  exact e.commutes a

variable [IsDomain (GenericHypersurface.CoordinateRing (Torus d) s)]

/-- Intrinsic horizontal comparison on a presentation of the literal
polar complement. All open-immersion and adapted-cover data are constructed. -/
theorem log_face_mem {t c : ℕ} (B : MvPolynomial (Index t c) K)
    (e : OpenRing d s ≃ₐ[K] FaceRing B ∅) (q : ℕ)
    {P : DifferentialProperty.{0,0} K} (hP : SerreClosed P)
    (hlog : P (logConnection (ambientMap d) (polarComplement d s)
      (polar_adapted_cover d s) (q:ℤ))) :
    P (gaussManinConnection
      (Spec.map (CommRingCat.ofHom (algebraMap K (FaceRing B ∅)))) (q:ℤ)) := by
  have : Smooth (chart d s e ≫ ambientMap d) := by
    rw [chart_over]
    infer_instance
  have hU : ∀ x : Spec (.of (Ambient d)), ∃ V, x∈V ∧
      Nonempty (Adapted (ambientMap d) (chart d s e).opensRange V) := by
    rw [chart_range]
    exact polar_adapted_cover d s
  have hl : P (logConnection (ambientMap d) (chart d s e).opensRange hU (q:ℤ)) := by
    revert hU
    rw [chart_range]
    intro hU
    exact hlog
  have h := RingComplex.open_property (ambientMap d) (q:ℤ) B ∅
    (chart d s e) (chart_over d s e) hU hP hl
  have transfer (p : Spec (.of (FaceRing B ∅)) ⟶ Spec (.of K))
      (hp : Smooth p) (he : p=Spec.map (CommRingCat.ofHom (algebraMap K (FaceRing B ∅)))) :
      P (@gaussManinConnection _ p hp (q:ℤ)) →
        P (gaussManinConnection
          (Spec.map (CommRingCat.ofHom (algebraMap K (FaceRing B ∅)))) (q:ℤ)) := by
    subst p
    exact id
  exact transfer _ _ (chart_over d s e) h

/-- The ordinary period's empty-face algebra is the original localization. -/
def ordinaryFaceCoordinates (d : ℕ) :
    Localization.Away (GenericHypersurface.equationPolynomial
      (Torus d) (ordinarySymbol d)) ≃ₐ[K] TorusSeedCohomology.OrdinaryRing d :=
  (ordinaryOpenCoordinates d).trans (emptyFaceEquiv (TorusSeedCohomology.ordinaryPole d))

/-- The signed period has the same exact identification for its own symbol. -/
def alternatingFaceCoordinates (d : ℕ) :
    Localization.Away (GenericHypersurface.equationPolynomial
      (Torus d) (alternatingSymbol d)) ≃ₐ[K] TorusSeedCohomology.AlternatingRing d :=
  (alternatingOpenCoordinates d).trans (emptyFaceEquiv (TorusSeedCohomology.alternatingPole d))

/-- The ordinary seed is a Serre consequence of the logarithmic connection
on the original torus polar complement, in degree `r-1`. -/
theorem ordinary_log_reduction (n : ℕ) {P : DifferentialProperty.{0,0} K}
    (hP : SerreClosed P)
    (h : P (logConnection (ambientMap (n+1))
      (polarComplement (n+1) (ordinarySymbol (n+1)))
      (polar_adapted_cover (n+1) (ordinarySymbol (n+1))) ((n+1:ℕ):ℤ))) :
    P (formalDerivativeConnection (PowerSeries.mk (fun k => (ordinary (n+2) k : ℚ)))) := by
  apply TorusSeedCohomology.ordinary_reduction n hP
  exact log_face_mem (n+1) (ordinarySymbol (n+1)) (TorusSeedCohomology.ordinaryPole (n+1))
    (ordinaryFaceCoordinates (n+1)) (n+1) hP h

/-- The signed seed has the same intrinsic comparison in its original parameter. -/
theorem alternating_log_reduction (n : ℕ) {P : DifferentialProperty.{0,0} K}
    (hP : SerreClosed P)
    (h : P (logConnection (ambientMap (n+1))
      (polarComplement (n+1) (alternatingSymbol (n+1)))
      (polar_adapted_cover (n+1) (alternatingSymbol (n+1))) ((n+1:ℕ):ℤ))) :
    P (formalDerivativeConnection (PowerSeries.mk (fun k => (alternating (n+2) k : ℚ)))) := by
  apply TorusSeedCohomology.alternating_reduction n hP
  exact log_face_mem (n+1) (alternatingSymbol (n+1)) (TorusSeedCohomology.alternatingPole (n+1))
    (alternatingFaceCoordinates (n+1)) (n+1) hP h

/-- Every simple constituent of the ordinary seed lies in the actual
logarithmic connection on its original polar complement. -/
theorem ordinary_seed_log (n : ℕ) {V : Type} [AddCommGroup V] [Module K V]
    {G : Connection K V} (hG : G.Simple)
    (hseed : G.IsSubquotientOf
      (formalDerivativeConnection (PowerSeries.mk (fun k => (ordinary (n+2) k : ℚ))))) :
    G.IsSubquotientOf (logConnection (ambientMap (n+1))
      (polarComplement (n+1) (ordinarySymbol (n+1)))
      (polar_adapted_cover (n+1) (ordinarySymbol (n+1))) ((n+1:ℕ):ℤ)) := by
  by_contra hn
  exact ordinary_log_reduction n hG.exclusion_serreClosed hn hseed

/-- The same actual logarithmic realization for every simple signed seed constituent. -/
theorem alternating_seed_log (n : ℕ) {V : Type} [AddCommGroup V] [Module K V]
    {G : Connection K V} (hG : G.Simple)
    (hseed : G.IsSubquotientOf
      (formalDerivativeConnection (PowerSeries.mk (fun k => (alternating (n+2) k : ℚ))))) :
    G.IsSubquotientOf (logConnection (ambientMap (n+1))
      (polarComplement (n+1) (alternatingSymbol (n+1)))
      (polar_adapted_cover (n+1) (alternatingSymbol (n+1))) ((n+1:ℕ):ℤ)) := by
  by_contra hn
  exact alternating_log_reduction n hG.exclusion_serreClosed hn hseed

/-- The actual ordinary seed residue alternative: ambient torus degree
`r-1`, or the literal polar hypersurface in degree `r-2`. -/
theorem ordinary_seed_residue (n : ℕ) {V : Type} [AddCommGroup V] [Module K V]
    {G : Connection K V} (hG : G.Simple)
    (hseed : G.IsSubquotientOf
      (formalDerivativeConnection (PowerSeries.mk (fun k => (ordinary (n+2) k : ℚ))))) :
    G.IsSubquotientOf (gaussManinConnection (ambientMap (n+1)) ((n+1:ℕ):ℤ)) ∨
      G.IsSubquotientOf (gaussManinConnection
        ((polarDivisor (n+1) (ordinarySymbol (n+1))).subschemeι≫ambientMap (n+1)) (n:ℤ)) := by
  have h := polar_simple_constituent (n+1) (ordinarySymbol (n+1)) ((n+1:ℕ):ℤ)
    hG (ordinary_seed_log n hG hseed)
  rcases h with ha | hb
  · exact Or.inl ha
  · right
    have transfer (q : ℤ) (he : q=(n:ℤ)) :
        G.IsSubquotientOf (gaussManinConnection
          ((polarDivisor (n+1) (ordinarySymbol (n+1))).subschemeι≫ambientMap (n+1)) q) →
        G.IsSubquotientOf (gaussManinConnection
          ((polarDivisor (n+1) (ordinarySymbol (n+1))).subschemeι≫ambientMap (n+1)) (n:ℤ)) := by
      subst q
      exact id
    exact transfer _ (by omega) hb

/-- The corresponding residue alternative for the signed seed, over
the same original parameter field and its actual integral polar divisor. -/
theorem alternating_seed_residue (n : ℕ) {V : Type} [AddCommGroup V] [Module K V]
    {G : Connection K V} (hG : G.Simple)
    (hseed : G.IsSubquotientOf
      (formalDerivativeConnection (PowerSeries.mk (fun k => (alternating (n+2) k : ℚ))))) :
    G.IsSubquotientOf (gaussManinConnection (ambientMap (n+1)) ((n+1:ℕ):ℤ)) ∨
      G.IsSubquotientOf (gaussManinConnection
        ((polarDivisor (n+1) (alternatingSymbol (n+1))).subschemeι≫ambientMap (n+1)) (n:ℤ)) := by
  have h := polar_simple_constituent (n+1) (alternatingSymbol (n+1)) ((n+1:ℕ):ℤ)
    hG (alternating_seed_log n hG hseed)
  rcases h with ha | hb
  · exact Or.inl ha
  · right
    have transfer (q : ℤ) (he : q=(n:ℤ)) :
        G.IsSubquotientOf (gaussManinConnection
          ((polarDivisor (n+1) (alternatingSymbol (n+1))).subschemeι≫ambientMap (n+1)) q) →
        G.IsSubquotientOf (gaussManinConnection
          ((polarDivisor (n+1) (alternatingSymbol (n+1))).subschemeι≫ambientMap (n+1)) (n:ℤ)) := by
      subst q
      exact id
    exact transfer _ (by omega) hb

end
end BinomialPowerSums.TorusSeedResidue
