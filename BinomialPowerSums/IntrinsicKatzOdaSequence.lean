import BinomialPowerSums.KatzOdaSheafComplex
import BinomialPowerSums.DeRhamProjectionOnSchemes

/-! # The intrinsic Katz–Oda sequence on a smooth scheme
The middle complex here is formed using the actual structure morphism
to Spec ℚ. The quotient is the relative de Rham complex over ℚ(z), with
scalars restricted only after formation of its sheaves. -/

namespace BinomialPowerSums.UniversalExterior
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
noncomputable section
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of K))

private abbrev midIso := (algebraPresheafComplexIso (structureAlgebrasBaseIso (k := ℚ) p)).symm
private abbrev rightIso := relativeOverBaseIso (k := ℚ) (SchemeForms.regularAlgebras p)

private def delayTransportAt {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    {F G : CochainComplex C ℕ} (e : F ≅ G) : (i : ℕ) → (degreeDelay F).X i ≅ (degreeDelay G).X i
  | 0 => Iso.refl _
  | i+1 => (HomologicalComplex.eval C (.up ℕ) i).mapIso e

/-- A comparison of relative complexes also compares their signed degree shifts. -/
def delayTransport {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    {F G : CochainComplex C ℕ} (e : F ≅ G) : degreeDelay F ≅ degreeDelay G := by
  refine HomologicalComplex.Hom.isoOfComponents (delayTransportAt e) ?_
  rintro i j rfl
  cases i with
  | zero => rw [degreeDelay_zero_d, degreeDelay_zero_d, comp_zero, zero_comp]
  | succ i =>
    rw [degreeDelay_succ_d, degreeDelay_succ_d, Preadditive.neg_comp, Preadditive.comp_neg]
    exact congrArg Neg.neg (e.hom.comm i (i+1))

private abbrev leftIso := delayTransport (rightIso p)

/-- The Katz–Oda sequence with its canonical absolute and relative
structure-sheaf complexes and the intrinsic projection. -/
def intrinsicKatzOdaSequence :=
  ShortComplex.mk ((leftIso p).inv ≫ (katzOdaSequence p).f ≫ (midIso p).hom) (absoluteRelativeProjection (k := ℚ) p) (by
    change ((leftIso p).inv ≫ (katzOdaSequence p).f ≫ (midIso p).hom) ≫
      (midIso p).inv ≫ (katzOdaSequence p).g ≫ (rightIso p).hom = 0
    simp [Category.assoc, (katzOdaSequence p).zero_assoc])

/-- The unbundled and intrinsic realizations of the transitivity
sequence agree as short complexes of sheaf complexes. -/
def intrinsicKatzOdaSequenceIso : katzOdaSequence p ≅ intrinsicKatzOdaSequence p :=
  ShortComplex.isoMk (leftIso p) (midIso p) (rightIso p)
    (by simp [intrinsicKatzOdaSequence])
    (by
      change (katzOdaSequence p).g ≫ (rightIso p).hom =
        (midIso p).hom ≫ (midIso p).inv ≫ (katzOdaSequence p).g ≫ (rightIso p).hom
      simp)

/-- Exactness of the intrinsic sequence for every smooth ℚ(z)-scheme. -/
theorem intrinsicKatzOdaSequence_shortExact [Smooth p] : (intrinsicKatzOdaSequence p).ShortExact :=
  ShortComplex.shortExact_of_iso (intrinsicKatzOdaSequenceIso p) (katzOdaSequence_shortExact p)

end
end BinomialPowerSums.UniversalExterior
