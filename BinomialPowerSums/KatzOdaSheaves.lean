import BinomialPowerSums.CanonicalDzDifferential
import BinomialPowerSums.DeRhamProjectionOnSchemes
import BinomialPowerSums.SmoothScalarCharts
import BinomialPowerSums.RightDegreeDelay
import BinomialPowerSums.BasisExactSheafification
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # The Katz–Oda exact sequence on a smooth scheme over ℚ(z)

The kernel of the projection from absolute to relative forms is the
relative complex shifted one place to the right, with the negative
differential. The inclusion is induced by wedging on the left with dz.
It is canonical on all rings of sections. Exactness can therefore be
checked on the basis of standard smooth affine opens.
-/
namespace BinomialPowerSums.ParameterCotangent
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace UniversalExterior
open scoped ExteriorAlgebra ZeroObject
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000

private instance (priority := 50) lowerAlg (A : CommAlgCat.{0} K) : Algebra ℚ A :=
  ((algebraMap K A).comp (algebraMap ℚ K)).toAlgebra

private instance (priority := 50) lowerTower (A : CommAlgCat.{0} K) : IsScalarTower ℚ K A :=
  by
    constructor
    intro q r a
    rw [RatFunc.smul_eq_C_mul]
    simp only [Algebra.smul_def, map_mul, mul_assoc]
    have h : (algebraMap K A).comp RatFunc.C = algebraMap ℚ A := Subsingleton.elim _ _
    rw [show algebraMap K A (RatFunc.C q) = algebraMap ℚ A q from RingHom.congr_fun h q]

private abbrev res := ModuleCat.restrictScalars (algebraMap ℚ K)

/-- The left map of the exact sequence as a transformation on K-algebras. -/
def wedgeDzNat (q : ℕ) :
    formFunctor K q ⋙ res ⟶ lowerAlgebras ℚ K ⋙ formFunctor ℚ (q+1) where
  app A := ModuleCat.ofHom (X := ((formFunctor K q ⋙ res).obj A))
    (Y := ((lowerAlgebras ℚ K ⋙ formFunctor ℚ (q+1)).obj A))
    { toFun := canonicalWedgeDz (A := A) q
      map_add' := map_add _
      map_smul' := fun c x => by
        let w : ⋀[A]^q Ω[A⁄K] := x
        change canonicalWedgeDz q ((algebraMap ℚ K c) • w) =
          (algebraMap ℚ A c) • canonicalWedgeDz q w
        rw [← IsScalarTower.algebraMap_smul A (algebraMap ℚ K c), map_smul]
        rfl }
  naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun w =>
    (LinearMap.congr_fun (canonicalWedgeDz_natural f.hom q) w).symm

variable {T : TopCat.{0}} (V : (Opens T)ᵒᵖ ⥤ CommAlgCat.{0} K)
private abbrev absV := V ⋙ lowerAlgebras ℚ K
private abbrev relP (q : ℕ) := formPresheaf V q ⋙ res
private abbrev relD (q : ℕ) := Functor.whiskerRight (presheafDifferential V q) res
private abbrev Sh := presheafToSheaf (Opens.grothendieckTopology T) (ModuleCat.{0} ℚ)
private abbrev rel := relativeOverBase (k := ℚ) V
private abbrev abs := fromAlgebraPresheaf (absV V)

private abbrev dzP (q : ℕ) : relP V q ⟶ formPresheaf (absV V) (q+1) :=
  Functor.whiskerLeft V (wedgeDzNat q)

private abbrev projP (q : ℕ) : formPresheaf (absV V) q ⟶ relP V q :=
  Functor.whiskerLeft V (baseProjectionNat q)

private theorem dzP_d (q : ℕ) :
    dzP V q ≫ presheafDifferential (absV V) (q+1) =
      -(relD V q ≫ dzP V (q+1)) := by
  apply NatTrans.ext
  funext U
  exact ModuleCat.hom_ext <| LinearMap.ext fun w =>
    LinearMap.congr_fun (canonicalWedgeDz_d (A := V.obj U) q) w

private theorem dzP_projP (q : ℕ) : dzP V q ≫ projP V (q+1) = 0 := by
  apply NatTrans.ext
  funext U
  exact ModuleCat.hom_ext <| LinearMap.ext fun w =>
    LinearMap.congr_fun (projection_canonicalWedgeDz (A := V.obj U) q) w

private def dzMap : ∀ q : ℕ, (degreeDelay (rel V)).X q ⟶ (abs V).X q
  | 0 => 0
  | q+1 => Sh.map (dzP V q)

/-- The map of sheaf complexes from the signed shift to absolute forms. -/
def dzInclusion : degreeDelay (rel V) ⟶ abs V :=
  CochainComplex.ofHom (dzMap V) fun q => by
    cases q with
    | zero =>
      erw [degreeDelay_zero_d (rel V)]
      exact zero_comp.trans zero_comp.symm
    | succ q =>
      erw [degreeDelay_succ_d (rel V) q, fromAlgebraPresheaf_d]
      change Sh.map (dzP V q) ≫ Sh.map (presheafDifferential (absV V) (q+1)) =
        (-(rel V).d q (q+1)) ≫ Sh.map (dzP V (q+1))
      rw [show (rel V).d q (q+1) = Sh.map (relD V q) by apply CochainComplex.of_d,
        Preadditive.neg_comp, ← Functor.map_comp, ← Functor.map_comp, dzP_d, Functor.map_neg]

/-- The short complex is defined without any assumption on V. -/
def katzOdaSequence : ShortComplex (CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℚ) T) ℕ) :=
  ShortComplex.mk (dzInclusion V) (baseProjectionSheafComplex (k:=ℚ) V) (by
    apply HomologicalComplex.hom_ext
    intro q
    cases q with
    | zero => exact zero_comp
    | succ q =>
      change Sh.map (dzP V q) ≫ Sh.map (projP V (q+1)) = 0
      rw [← Functor.map_comp, dzP_projP, Functor.map_zero])

/-- Exactness on the scheme follows from local exactness on smooth affines. -/
theorem katzOdaSequence_shortExact {X : Scheme} (p : X ⟶ Spec (.of K)) [Smooth p] :
    (katzOdaSequence (SchemeForms.regularAlgebras p)).ShortExact := by
  let V := SchemeForms.regularAlgebras p
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  cases n with
  | zero =>
    have hi := baseProjectionSheafComplex_iso_zero (k:=ℚ) V
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · apply (ShortComplex.exact_iff_mono _ (by rfl)).mpr
      exact inferInstanceAs (Mono ((baseProjectionSheafComplex (k:=ℚ) V).f 0))
    · constructor
      intro Y g h _
      exact (isZero_zero _).eq_of_tgt g h
    · exact inferInstanceAs (Epi ((baseProjectionSheafComplex (k:=ℚ) V).f 0))
  | succ q =>
    let B := {U : Opens X // IsAffineOpen U ∧ Algebra.IsStandardSmooth K (V.obj (op U))}
    have hB : Opens.IsBasis (Set.range (fun U : B => U.val)) := by
      erw [Subtype.range_val]
      exact SchemeForms.isBasis_standardSmooth p
    let S := ShortComplex.mk (dzP V q) (projP V (q+1)) (dzP_projP V q)
    apply BasisSheafification.shortExact_of_basis _ hB S
    intro U
    have := U.property.2
    obtain ⟨hi, he, hs⟩ := canonical_short_exact_of_standardSmooth (A := V.obj (op U.val)) q
    refine ShortComplex.ShortExact.mk' ?_ ((ModuleCat.mono_iff_injective _).mpr hi)
      ((ModuleCat.epi_iff_surjective _).mpr hs)
    rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx => (he x).mp hx

end
end BinomialPowerSums.ParameterCotangent
