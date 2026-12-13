import BoundaryStrata.TorusSeedResidue
import BinomialPowerSums.TorusTopRankOne
import BinomialPowerSums.AffineIsoConnection

/-! # The scalar constituents of the actual torus in top degree

The logarithmic volume calculation takes place in the literal localization.
Scheme-coordinate and Katz--Oda comparisons transfer it to the original
scalar-extended torus. Every simple constituent of its top Gauss--Manin
module is a subquotient of the scalar connection.
-/

namespace BinomialPowerSums.TorusAmbientCohomology
open AlgebraicGeometry CategoryTheory Scheme TopologicalSpace
open TorusHypersurface RelativeTopDeRham FaceStratumDeRham TorusBlockCohomology
open PeriodSubquotient ParameterCotangent RelativePeriodAlgebra UniversalExterior DivisorialLog HarmonicPeriods
open scoped TensorProduct
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter smooth_faceStructure
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000

private abbrev P (d : ℕ) := MvPolynomial (Index d 0) K
private abbrev R (d : ℕ) := OpenRing (1 : P d)

private def indexCoordinates (d : ℕ) : Fin d ≃ Index d 0 :=
  (Equiv.sumEmpty (Fin d) (Fin 0)).symm

private def polynomialCoordinates (d : ℕ) :
    (K ⊗[ℚ] MvPolynomial (Fin d) ℚ) ≃ₐ[K] P d :=
  (MvPolynomial.algebraTensorAlgEquiv ℚ K).trans (MvPolynomial.renameEquiv K (indexCoordinates d))

private theorem monomial_coordinates (d : ℕ) :
    polynomialCoordinates d ((1:K) ⊗ₜ[ℚ] TorusHypersurface.monomial d)=
      polarPolynomial (1 : P d) := by
  simp [polynomialCoordinates,TorusHypersurface.monomial,polarPolynomial,indexCoordinates]

/-- The original scalar-extended torus is the genuine one-denominator
principal-open algebra used in the top-density calculation. -/
def coordinates (d : ℕ) : Ambient d ≃ₐ[K] R d :=
  (IsLocalization.Away.tensorProductEquivTMulRight ℚ K
    (TorusHypersurface.monomial d) (Torus d)).trans
      (IsLocalization.algEquivOfAlgEquiv _ _ (polynomialCoordinates d) (by
        rw [Submonoid.map_powers,monomial_coordinates]))

def faceCoordinates (d : ℕ) : Ambient d ≃ₐ[K] FaceRing (1 : P d) ∅ :=
  (coordinates d).trans (emptyFaceEquiv (1 : P d))

def chart (d : ℕ) : Spec (.of (FaceRing (1 : P d) ∅)) ⟶ Spec (.of (Ambient d)) :=
  Spec.map (CommRingCat.ofHom (faceCoordinates d).toRingHom)

instance chart_iso (d : ℕ) : IsIso (chart d) := by
  have : IsIso (CommRingCat.ofHom (faceCoordinates d).toRingHom) :=
    inferInstanceAs (IsIso (faceCoordinates d).toRingEquiv.toCommRingCatIso.hom)
  unfold chart
  infer_instance

theorem chart_over (d : ℕ) : chart d≫ambientMap d=
    Spec.map (CommRingCat.ofHom (algebraMap K (FaceRing (1 : P d) ∅))) := by
  rw [chart,ambientMap,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact (faceCoordinates d).commutes

private theorem chart_adapted (n : ℕ) (x : Spec (.of (Ambient (n+1)))) :
    ∃ V, x∈V ∧ Nonempty (Adapted (ambientMap (n+1)) (chart (n+1)).opensRange V) := by
  obtain ⟨V,hx,⟨C⟩⟩ := polar_adapted_cover (n+1) (ordinarySymbol (n+1)) x
  rw [(chart (n+1)).opensRange_of_isIso]
  exact ⟨V,hx,⟨RingComplex.withoutBoundary C⟩⟩

/-- In top degree the actual torus has every Serre property enjoyed by
the scalar connection, with its canonical intrinsic parameter derivative. -/
theorem ambient_top_mem (n : ℕ) {Q : DifferentialProperty.{0,0} K} (hQ : SerreClosed Q)
    (h : Q (TorusResidue.scalarConnection («K» := K))) :
    Q (gaussManinConnection (ambientMap (n+1)) ((n+1:ℕ):ℤ)) := by
  have hf := intrinsic_top_mem n (1 : P (n+1)) hQ (TorusLaurentDensities.scalar_top_mem hQ h)
  apply RingComplex.affineIso_property (ambientMap (n+1)) (1 : P (n+1)) ∅
    (chart (n+1)) (chart_over (n+1)) (chart_adapted n) ((n+1:ℕ):ℤ) hQ
  have transfer (p : Spec (.of (FaceRing (1 : P (n+1)) ∅)) ⟶ Spec (.of K))
      (hp : Smooth p)
      (he : p=Spec.map (CommRingCat.ofHom (algebraMap K (FaceRing (1 : P (n+1)) ∅)))) :
      Q (gaussManinConnection
        (Spec.map (CommRingCat.ofHom (algebraMap K (FaceRing (1 : P (n+1)) ∅)))) ((n+1:ℕ):ℤ)) →
        Q (@gaussManinConnection _ p hp ((n+1:ℕ):ℤ)) := by
    subst p
    exact id
  exact transfer _ _ (chart_over (n+1)) hf

/-- Any actual simple constituent in top degree of the ambient torus is
already a subquotient of the rank-one scalar connection. -/
theorem simple_constituent_scalar (n : ℕ) {V : Type} [AddCommGroup V] [Module K V]
    (G : Connection K V) (hG : G.Simple)
    (h : G.IsSubquotientOf (gaussManinConnection (ambientMap (n+1)) ((n+1:ℕ):ℤ))) :
    G.IsSubquotientOf (TorusResidue.scalarConnection («K» := K)) := by
  by_contra hn
  exact (ambient_top_mem n hG.exclusion_serreClosed hn) h

/-- Rank greater than one excludes a subquotient of the scalar connection. -/
theorem not_scalar_of_finrank {V : Type} [AddCommGroup V] [Module K V]
    (G : Connection K V) (h : 1<Module.finrank K V) :
    ¬ G.IsSubquotientOf (TorusResidue.scalarConnection («K» := K)) := by
  rintro ⟨S,_,p,_,hp⟩
  have h₁ := LinearMap.finrank_le_finrank_of_surjective hp
  have h₂ := S.finrank_le
  rw [Module.finrank_self] at h₂
  omega

variable {V : Type} [AddCommGroup V] [Module K V]
  (G : Connection K V) (hG : G.Simple)
  (hscalar : ¬ G.IsSubquotientOf (TorusResidue.scalarConnection («K» := K)))

include hG hscalar

/-- Every nonscalar simple constituent of the actual ordinary seed occurs
in degree `r-2` on its literal smooth torus hypersurface. -/
theorem ordinary_seed_hypersurface (n : ℕ)
    (hseed : G.IsSubquotientOf
      (formalDerivativeConnection (PowerSeries.mk (fun k => (ordinary (n+2) k : ℚ))))) :
    G.IsSubquotientOf (gaussManinConnection
      ((polarDivisor (n+1) (ordinarySymbol (n+1))).subschemeι≫ambientMap (n+1)) (n:ℤ)) := by
  rcases TorusSeedResidue.ordinary_seed_residue n hG hseed with h|h
  · exact (hscalar (simple_constituent_scalar n G hG h)).elim
  · exact h

/-- The same actual degree drop holds for the signed seed and its original
parameter and literal signed hypersurface. -/
theorem alternating_seed_hypersurface (n : ℕ)
    (hseed : G.IsSubquotientOf
      (formalDerivativeConnection (PowerSeries.mk (fun k => (alternating (n+2) k : ℚ))))) :
    G.IsSubquotientOf (gaussManinConnection
      ((polarDivisor (n+1) (alternatingSymbol (n+1))).subschemeι≫ambientMap (n+1)) (n:ℤ)) := by
  rcases TorusSeedResidue.alternating_seed_residue n hG hseed with h|h
  · exact (hscalar (simple_constituent_scalar n G hG h)).elim
  · exact h

end
end BinomialPowerSums.TorusAmbientCohomology
