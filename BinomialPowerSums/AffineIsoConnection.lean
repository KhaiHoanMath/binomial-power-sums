import BinomialPowerSums.DivisorialOpenConnection
import BinomialPowerSums.FaceGaussManin

/-! # Intrinsic Gauss--Manin comparison for an isomorphic affine chart

When an open chart is an isomorphism, every logarithmic lattice consists
of regular forms. The existing Katz--Oda comparison then gives a horizontal
isomorphism between the intrinsic groups of the two scheme presentations.
-/

namespace BinomialPowerSums.DivisorialLog.RingComplex
open CategoryTheory AlgebraicGeometry TopologicalSpace UniversalExterior SchemeForms
open RelativePeriodAlgebra PeriodSubquotient ParameterCotangent VectorSheafScalars
open RelativeTopDeRham FaceStratumDeRham
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000

/-- Forgetting normal equations leaves an étale chart adapted to the
whole scheme, with an empty boundary. -/
def withoutBoundary {X : Scheme.{0}} {p : X ⟶ Spec (.of K)} {U V : Opens X}
    (C : Adapted p U V) : Adapted p ⊤ V where
  affine := C.affine
  dim := C.dim
  I := Empty
  coords := C.coords
  normal := ⟨Empty.elim,fun i => Empty.elim i⟩
  etale := C.etale
  prime := fun i => Empty.elim i
  regular := fun i => Empty.elim i
  cut := by simp [Scheme.basicOpen_one]

private theorem regularHom_isIso_of_top {X : TopCat.{0}}
    (R : (Opens X)ᵒᵖ ⥤ CommAlgCat.{0} K) (U : Opens X) (hU : U=⊤) (b : Option ℕ) :
    IsIso (regularHom R U b) := by
  have hi (n : ℕ) : IsIso (regular R U b n) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro V
    exact regular_isIso_app R U b (hU ▸ le_top) n
  have hn (n : ℕ) : IsIso ((regularHom R U b).f n) := by
    change IsIso (GeneratedFormSheaf.sheafify.map (regular R U b n))
    have := hi n
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [Smooth p]
  [IsSeparated p] {t c : ℕ} (B : MvPolynomial (Index t c) K) (E : Set (Fin c × Bool))
  (i : Spec (.of (FaceRing B E)) ⟶ X) [IsIso i]
  (hi : i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K (FaceRing B E))))
  (hU : ∀ x : X, ∃ V : Opens X, x∈V ∧ Nonempty (Adapted p i.opensRange V))
  (q : ℤ)

/-- Intrinsic topological and parameter comparison on a genuine scheme
isomorphism, not merely an algebraic identification of coefficient rings. -/
def affineIsoHyper :
    hypercohomology (sheafDeRhamComplex p) q ≅
      hypercohomology (sheafDeRhamComplex (i≫p)) q := by
  let e := openFaceComplexIso p B E i hi
  let e' : AffineDirectImage.bounded (sheafDeRhamComplex (i≫p)) ≅
      AffineDirectImage.bounded (stratumSheafComplex B E) :=
    ObjectProperty.isoMk _ ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso e)
  have : IsIso (AffineDirectImage.comparison i.base (sheafDeRhamComplex (i≫p))) :=
    (NatTrans.isIso_app_iff_of_iso
      (AffineDirectImage.image («K» := K) i.base).rightDerivedFunctorPlusUnit
      ((HomotopyCategory.Plus.quotient _).mapIso e')).mpr
        (AffineDirectImage.isIso_stratum_directImage_over_affine B E i p)
  have := regularHom_isIso_of_top (regularAlgebras p) i.opensRange (i.opensRange_of_isIso) none
  exact ((hyperFunctor K X q).mapIso (asIso (regularHom (regularAlgebras p) i.opensRange none))) ≪≫
    adjointHyperIso i p q hU

theorem affineIsoHyper_horizontal :
    (gaussManinConnection p q).Horizontal (gaussManinConnection (i≫p) q)
      (affineIsoHyper p B E i hi hU q).hom.hom := by
  have h₀ := regular_horizontal (regularAlgebras p) i.opensRange none
    (katzOdaSequence_shortExact p) (sequence_shortExact p i.opensRange none hU) q
  have h₁ := open_horizontal i p hU q none (faceKatzOda_direct_shortExact B E p i hi)
  intro x
  exact (congrArg _ (h₀ x)).trans (h₁ _)

include hi hU in
/-- Any Serre property of the intrinsic affine group transfers back to an
isomorphic presentation, with the canonical parameter connection. -/
theorem affineIso_property {P : DifferentialProperty.{0,0} K} (hP : SerreClosed P)
    (h : P (gaussManinConnection (i≫p) q)) : P (gaussManinConnection p q) := by
  let e := (affineIsoHyper p B E i hi hU q).toLinearEquiv
  apply hP.equiv _ _ e.symm _ h
  intro y
  apply e.injective
  change e (e.symm ((gaussManinConnection (i≫p) q).deriv y))=
    e ((gaussManinConnection p q).deriv (e.symm y))
  rw [e.apply_symm_apply]
  exact ((affineIsoHyper_horizontal p B E i hi hU q (e.symm y)).trans
    (congrArg _ (e.apply_symm_apply y))).symm

end
end BinomialPowerSums.DivisorialLog.RingComplex
