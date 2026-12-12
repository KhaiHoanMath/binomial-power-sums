import BinomialPowerSums.DivisorialOpenSequence
import BinomialPowerSums.VectorSheafImageKatzOda
import BinomialPowerSums.KatzOdaAffineSplitting
import BinomialPowerSums.SmoothParameterLift

/-! # Horizontal restriction to affine charts

An open immersion induces a map from the ordinary Katz–Oda sequence
to the termwise direct image of the sequence on the open. For a smooth
affine chart, a lift of parameter differentiation splits the projection
in each degree, so this direct image remains exact. This gives horizontal
restriction on hypercohomology, even on a nonseparated ambient scheme.
-/

namespace BinomialPowerSums.MiddleDescent
open CategoryTheory AlgebraicGeometry UniversalExterior ParameterCotangent
open RelativePeriodAlgebra PeriodSubquotient VectorSheafScalars VectorSheafImage
open DivisorialLog.RingComplex DerivedOpenDirectImage
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 6000

section Restriction
variable {X Y : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j]
  (p : X ⟶ Spec (.of K))

/-- Restriction to the open as a map to an ordinary direct image. -/
def restrictionComplex :
    sheafDeRhamComplex p ⟶ (directComplex j K).obj (sheafDeRhamComplex (j ≫ p)) :=
  unit j K _ ≫ (directComplex j K).map (deRhamOpenIso p j).hom

private abbrev V := SchemeForms.regularAlgebras p
private abbrev W := SchemeForms.regularAlgebras (j ≫ p)

/-- The map of sequences can be factored through the logarithmic sequence
on the same open without any exactness assumption on that intermediate
sequence. -/
private def restrictionSequence : katzOdaSequence (V p) ⟶
    (katzOdaSequence (W j p)).map (directComplex j ℚ) :=
  sequenceRegular (V p) j.opensRange none ≫ openSequenceMap j p none

private theorem restrictionSequence_delay (n : ℕ) :
    (restrictionSequence j p).τ₁.f (n+1) = (restrictionSequence j p).τ₃.f n := rfl

private theorem restrictionSequence_quotient :
    (restrictionSequence j p).τ₃ = (relativeOverBaseIso (k := ℚ) (V p)).hom ≫
      lowerMap j.base (restrictionComplex j p) := by
  change relativeRegular (V p) j.opensRange none ≫ (openSequenceMap j p none).τ₃ = _
  rw [openSequenceMap_quotient, ← Category.assoc, relativeRegular_iso, Category.assoc,
    ← Functor.map_comp_assoc, regularHom_adjoint]
  rfl

/-- The map induced by restriction to the open on hypercohomology. -/
def restriction (q : ℤ) :
    DivisorialLog.hypercohomology (sheafDeRhamComplex p) q →ₗ[K]
      DivisorialLog.hypercohomology (sheafDeRhamComplex (j ≫ p)) q :=
  (onGroups j.base q (restrictionComplex j p)).hom

theorem restriction_horizontal [Smooth p] (q : ℤ)
    (h : ((katzOdaSequence (W j p)).map (directComplex j ℚ)).ShortExact) :
    (gaussManinConnection p q).Horizontal (gaussManinConnection (j ≫ p) q)
      (restriction j p q) := by
  refine katzOda_horizontal j.base q (restrictionComplex j p)
    (relativeOverBaseIso (k := ℚ) (V p)) (katzOdaSequence_shortExact (j ≫ p))
    (katzOdaSequence_shortExact p) h (restrictionSequence j p)
    (restrictionSequence_delay j p) (restrictionSequence_quotient j p) _ ?_
  intro x
  let e := relativeHyperIso (V p) q
  let d := katzOdaBoundary p q
  exact ConcreteCategory.congr_hom e.inv_hom_id (d (e.hom x))

end Restriction

section Affine
variable (L : Type) [CommRing L] [Algebra K L]
private abbrev π := Spec.map (CommRingCat.ofHom (algebraMap K L))
private abbrev T := PrimeSpectrum.Top L

private theorem affine_map_exact [Smooth (π L)] {D : Type*} [Category* D] [Abelian D]
    (F : TopCat.Sheaf (ModuleCat.{0} ℚ) (T L) ⥤ D) [F.Additive] :
    ((katzOdaSequence (SchemeForms.regularAlgebras (π L))).map
      (F.mapHomologicalComplex (.up ℕ))).ShortExact := by
  have : Algebra.Smooth K L := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp (show Smooth (π L) from inferInstance))
  obtain ⟨P,hP⟩ := SmoothParameterLift.exists_derivation K L
  let e := katzOdaSequenceIso (affineAlgebrasIso K L)
  have he := ShortComplex.shortExact_of_iso e (katzOdaSequence_shortExact (π L))
  apply ShortComplex.shortExact_of_iso ((F.mapHomologicalComplex (.up ℕ)).mapShortComplex.mapIso e.symm)
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  have h := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp he n
  let s := ShortComplex.Splitting.ofExactOfSection _ h.exact
    (sectionLift P hP n) (sectionLift_proj P hP n) h.mono_f
  exact (s.map F).shortExact

private theorem affine_exact {X : Scheme.{0}} (j : Spec (.of L) ⟶ X)
    (f : Spec (.of L) ⟶ Spec (.of K)) (hf : f = π L) [Smooth f] :
    ((katzOdaSequence (SchemeForms.regularAlgebras f)).map
      ((direct ℚ j.base).mapHomologicalComplex (.up ℕ))).ShortExact := by
  subst f
  exact affine_map_exact L (direct ℚ j.base)

/-- The restriction map is horizontal on any smooth affine open. -/
theorem affine_horizontal {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [Smooth p]
    (j : Spec (.of L) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K L))) (q : ℤ) :
    (gaussManinConnection p q).Horizontal (gaussManinConnection (j ≫ p) q)
      (restriction j p q) :=
  restriction_horizontal j p q (affine_exact L j _ hj)

end Affine
end
end BinomialPowerSums.MiddleDescent
