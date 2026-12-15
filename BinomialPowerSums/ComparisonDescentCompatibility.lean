import BinomialPowerSums.ComparisonDescentOperations
import BinomialPowerSums.ComparisonDescentPull
import BinomialPowerSums.ComparisonDescentSequence

/-!
# Hypercohomological comparison on an arbitrary open

Restrict the actual Katz–Oda sequence. Its connecting endomorphism
intertwines the comparison because the pullback is exact. Relative
scalar multiplication is preserved by the same isomorphism.
-/

namespace BinomialPowerSums.AffineComparison
open CategoryTheory AlgebraicGeometry UniversalExterior ParameterCotangent
open RelativePeriodAlgebra PeriodSubquotient MiddleDescent TopologicalSpace
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000
open DivisorialLog.RingComplex
variable {X Y : Scheme.{0}} (j : Y ⟶ X) [IsOpenImmersion j]
  (p : X ⟶ Spec (.of K))
private abbrev V := SchemeForms.regularAlgebras p
private abbrev W := SchemeForms.regularAlgebras (j ≫ p)
private abbrev P := pullComplex j ℚ
private abbrev Φ := j.isOpenEmbedding.sheafPullback (ModuleCat.{0} ℚ)
private abbrev ρ := openRelative j p
private abbrev τ := openAbsolute j p

open OpenHypercohomology VectorSheafScalars HypercohomologyExact

attribute [local instance] relative_iso absolute_iso pull_zero pull_additive pull_colimits pull_limits

private abbrev R := relativeOverBase (k:=ℚ) (V p)
private abbrev Γ := DerivedOpenDirectImage.sections ℚ (TopCat.of Y)
private abbrev Ψ := pull ℚ j.base j.isOpenEmbedding
private abbrev U : Opens (TopCat.of X) := j.isOpenEmbedding.functor.obj ⊤
private abbrev Ω := OpenHypercohomology.sections ℚ (U j)

private instance omega_add : (Ω j).Additive := ⟨rfl⟩
private instance h_add : (Ψ j).Additive := pull_additive ℚ j.base j.isOpenEmbedding
private instance h_zero : (Ψ j).PreservesZeroMorphisms := pull_zero ℚ j.base j.isOpenEmbedding
private instance h_limits : CategoryTheory.Limits.PreservesFiniteLimits (Ψ j) := pull_limits ℚ j.base j.isOpenEmbedding
private instance h_colimits : CategoryTheory.Limits.PreservesFiniteColimits (Ψ j) := pull_colimits ℚ j.base j.isOpenEmbedding

abbrev localComplex := BoundaryCone.extend (R p)

def localScalar (a : K) : Operator (localComplex p) :=
  (nonnegativeQ _).map (scalarRelative (V p) a)

variable [Smooth p]

def localDerivative : Operator (localComplex p) :=
  connectingδ (katzOdaSequence_shortExact p) ≫ (identifyShift (shiftDelayIso (R p))).hom

omit [Smooth p] in
private theorem exact_pull (h : (katzOdaSequence (V p)).ShortExact) :
    ((katzOdaSequence (V p)).map (P j)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  exact ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp h n).map_of_exact (Ψ j)

variable (q : ℤ)

private abbrev hyperY := VectorSheafScalars.hyperFunctor ℚ (TopCat.of Y) q
abbrev compareMap :=
  (hyperY (Y:=Y) q).map (pulledSequence j p).τ₃ ≫
  (VectorSheafScalars.derived ℚ (TopCat.of Y) q).map
    ((mapNonnegativeIso (Ψ j)).hom.app (R p)) ≫
  (onOpenIso ℚ j.base j.isOpenEmbedding q).hom.app (localComplex p)

omit [Smooth p] in
theorem compareMap_iso : IsIso (compareMap j p q) := by
  have : IsIso (pulledSequence j p).τ₃ := inferInstanceAs (IsIso (inv (ρ j p)))
  unfold compareMap
  infer_instance

theorem compare_derivative :
    katzOdaBoundary (j ≫ p) q ≫ compareMap j p q =
      compareMap j p q ≫ (openH ℚ (U j) q).map (localDerivative p) := by
  let : (Ω j).Additive := omega_add j
  let : (Ψ j).Additive := h_add j
  let : (Γ (Y:=Y)).Additive := ⟨rfl⟩
  rw [localDerivative,Functor.map_comp]
  exact BoundaryCone.compare_delay (Ψ j) (Ω j) q (Γ (Y:=Y)) q
    (onOpenIso ℚ j.base j.isOpenEmbedding q).hom
    (katzOdaSequence_shortExact p) (katzOdaSequence_shortExact (j ≫ p))
    (exact_pull j p (katzOdaSequence_shortExact p)) (pulledSequence j p) (fun _ => rfl)

omit [Smooth p] in
theorem compare_scalar (a : K) :
    (hyperY (Y:=Y) q).map (scalarRelative (W j p) a) ≫ compareMap j p q =
      compareMap j p q ≫ (openH ℚ (U j) q).map (localScalar p a) := by
  let f := scalarRelative (V p) a
  let A := VectorSheafScalars.derived ℚ (TopCat.of Y) q
  let e := (mapNonnegativeIso (Ψ j)).hom
  let l := (onOpenIso ℚ j.base j.isOpenEmbedding q).hom
  let g := (extendNonnegative _).map f
  have h₁ : (hyperY (Y:=Y) q).map ((P j).map f) ≫ A.map (e.app (R p)) =
      A.map (e.app (R p)) ≫ A.map ((Ψ j).mapCochainComplexPlus.map g) := by
    exact (A.map_comp _ _).symm.trans
      ((congrArg A.map (e.naturality f)).trans (A.map_comp _ _))
  have h₂ : A.map ((Ψ j).mapCochainComplexPlus.map g) ≫ l.app (localComplex p) =
      l.app (localComplex p) ≫ (openH ℚ (U j) q).map (localScalar p a) :=
    l.naturality g
  unfold compareMap
  rw [← Category.assoc,← Functor.map_comp,scalar_commutes,Functor.map_comp,
    Category.assoc,← Category.assoc ((hyperY (Y:=Y) q).map ((P j).map f)),h₁,
    Category.assoc,h₂]
  simp only [Category.assoc]
  rfl

end
end BinomialPowerSums.AffineComparison
