import BinomialPowerSums.HypercohomologyBoundary
import BinomialPowerSums.DivisorialHypercohomology
import BinomialPowerSums.KatzOdaSheaves

/-! # The Katz–Oda operation on sheaf hypercohomology

For a smooth scheme over ℚ(z), the sequence with kernel dz ∧ Ω^{•−1}
gives a connecting map on hypercohomology of the relative de Rham
complex over ℚ. The signed degree shift in its first term cancels the
cohomological shift in the associated distinguished triangle. -/

namespace BinomialPowerSums.ParameterCotangent
open CategoryTheory AlgebraicGeometry TopologicalSpace UniversalExterior DivisorialLog
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

section Presheaf
variable {T : TopCat.{0}} {V W : (Opens T)ᵒᵖ ⥤ CommAlgCat.{0} K}
    (hV : (katzOdaSequence V).ShortExact) (hW : (katzOdaSequence W).ShortExact)
private abbrev R (V : (Opens T)ᵒᵖ ⥤ CommAlgCat.{0} K) := relativeOverBase (k := ℚ) V

/-- Connecting operation for any exact Katz–Oda sequence on a space. -/
def katzOdaBoundaryOfExact (q : ℤ) :
    hypercohomology (R V) q ⟶ hypercohomology (R V) q :=
  HypercohomologyExact.boundary (DerivedOpenDirectImage.sections ℚ T) q hV (shiftDelayIso (R V))

/-- The connecting operation commutes with a map of Katz–Oda sequences
whenever the kernel map is the signed shift of the quotient map. -/
theorem katzOdaBoundaryOfExact_naturality (φ : katzOdaSequence V ⟶ katzOdaSequence W)
    (hφ : ∀ n, φ.τ₁.f (n+1) = φ.τ₃.f n) (q : ℤ) :
    katzOdaBoundaryOfExact hV q ≫
        (HypercohomologyExact.derivedGroup (DerivedOpenDirectImage.sections ℚ T) q).map φ.τ₃ =
      (HypercohomologyExact.derivedGroup (DerivedOpenDirectImage.sections ℚ T) q).map φ.τ₃ ≫
        katzOdaBoundaryOfExact hW q :=
  HypercohomologyExact.boundary_naturality hV hW φ (DerivedOpenDirectImage.sections ℚ T) q
    (shiftDelayIso (R V)) (shiftDelayIso (R W))
    (shiftDelayIso_naturality (X := R V) (Y := R W) φ.τ₁ φ.τ₃ hφ)

end Presheaf

variable {X : Scheme} (p : X ⟶ Spec (.of K)) [Smooth p] (q : ℤ)

/-- The canonical operator induced by the actual short exact sequence on
a smooth scheme over the rational function field. -/
def katzOdaBoundary :
    hypercohomology (relativeOverBase (k := ℚ) (SchemeForms.regularAlgebras p)) q ⟶
      hypercohomology (relativeOverBase (k := ℚ) (SchemeForms.regularAlgebras p)) q :=
  katzOdaBoundaryOfExact (katzOdaSequence_shortExact p) q

/-- The same operator expressed on the complex obtained by restricting
the scalars of the relative de Rham sheaves after sheafification. -/
def restrictedKatzOdaBoundary :
    let C := ((restrictVectorSheaves ℚ K (TopCat.of X)).mapHomologicalComplex (.up ℕ)).obj
      (sheafDeRhamComplex p)
    hypercohomology C q ⟶ hypercohomology C q :=
  let e := hypercohomologyIso (relativeOverBaseIso (k := ℚ) (SchemeForms.regularAlgebras p)).hom q
  e.inv ≫ katzOdaBoundary p q ≫ e.hom

theorem katzOdaBoundary_compare :
    let e := hypercohomologyIso (relativeOverBaseIso (k := ℚ) (SchemeForms.regularAlgebras p)).hom q
    katzOdaBoundary p q ≫ e.hom = e.hom ≫ restrictedKatzOdaBoundary p q := by
  simp only [restrictedKatzOdaBoundary, Iso.hom_inv_id_assoc]

end
end BinomialPowerSums.ParameterCotangent
