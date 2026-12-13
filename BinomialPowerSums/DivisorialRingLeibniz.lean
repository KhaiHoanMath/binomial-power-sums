import BinomialPowerSums.DivisorialRingScalars
import BinomialPowerSums.KatzOdaLeibniz

/-! # The Leibniz rule in every logarithmic weight

The absolute lattice is stable under multiplication by rational
functions of the parameter. The resulting graded lift has defect
dz wedged with multiplication by the derivative on the relative lattice.
This yields the Leibniz rule for the connecting map in all degrees,
including the unbounded weight convention for the full log complex.
-/

namespace BinomialPowerSums.DivisorialLog.RingComplex
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open UniversalExterior ParameterCotangent
open scoped ExteriorAlgebra ZeroObject
noncomputable section
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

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

open RelativePeriodAlgebra DerivedBoundary HomologicalComplex
attribute [local instance] HasDerivedCategory.standard

private theorem scalar_mem {A S : CommAlgCat.{0} K} (f : A →ₐ[K] S) (a : K)
    (n w : ℕ) {x : ⋀[S]^n Ω[S⁄ℚ]} (h : x ∈ ringWeight (f.restrictScalars ℚ) n w) :
    algebraMap K S a • x ∈ ringWeight (f.restrictScalars ℚ) n w := by
  let : Algebra A S := f.toRingHom.toAlgebra
  let : IsScalarTower ℚ A S := IsScalarTower.of_algebraMap_eq fun c =>
    ((f.restrictScalars ℚ).commutes c).symm
  let v := fun c : {c : A // IsUnit (f c)} => c.property.unit
  rw [← f.commutes a]
  change algebraMap A S (algebraMap K A a) • x ∈ LogBoundary.weight («K»:=ℚ) (A:=A) v n w
  rw [IsScalarTower.algebraMap_smul]
  exact Submodule.smul_mem _ _ h

variable {X : TopCat.{0}} (R : (Opens X)ᵒᵖ ⥤ CommAlgCat.{0} K) (U : Opens X)
    (b : Option ℕ)

private abbrev sec (V : (Opens X)ᵒᵖ) := R.obj ((meetFunctor U).obj V)

private def absMul (a : K) (n : ℕ) : absP R U b n ⟶ absP R U b n where
  app V := ModuleCat.ofHom (X := (absP R U b n).obj V) (Y := (absP R U b n).obj V)
    { toFun := fun x => ⟨algebraMap K (sec R U V) a • x.1,
        scalar_mem (rho R U V) a n (bound b n) x.2⟩
      map_add' := fun x y => Subtype.ext (smul_add _ x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul
        (scalarForm ℚ (algebraMap K (sec R U V) a) n) c x.val) }
  naturality V W i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact CategoryTheory.congr_fun ((ParameterCotangent.scalarAbsoluteP R a n).naturality
      ((meetFunctor U).map i)) x.1

private theorem absMul_proj (a : K) (n : ℕ) :
    absMul R U b a n ≫ projP R U b n = projP R U b n ≫ scalarRelativeP R U b a n := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply rel_ext R U b n V
  let y : ⋀[sec R U V]^n Ω[sec R U V⁄ℚ] := x.1
  change ParameterCotangent.projection n (algebraMap K (sec R U V) a • y) =
    a • ParameterCotangent.projection (S:=sec R U V) n y
  rw [map_smul, IsScalarTower.algebraMap_smul]

private theorem absMul_dz (a : K) (n : ℕ) :
    dzP R U b n ≫ absMul R U b a (n+1) = scalarRelativeP R U b a n ≫ dzP R U b n := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let y : ⋀[sec R U V]^n Ω[sec R U V⁄K] := x.1
  change algebraMap K (sec R U V) a • canonicalWedgeDz n y =
    canonicalWedgeDz n (a • y)
  rw [← IsScalarTower.algebraMap_smul (sec R U V) a, map_smul]

private theorem absMul_d (a : K) (q : ℕ) :
    absMul R U b a q ≫ differential (lower R) U b q =
      differential (lower R) U b q ≫ absMul R U b a (q+1) +
      projP R U b q ≫ scalarRelativeP R U b (rationalParameter.deriv a) q ≫ dzP R U b q := by
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have h := LinearMap.congr_fun (absoluteScalarDefect (A:=sec R U V) a q) x.1
  simp only [LinearMap.add_apply, LinearMap.restrictScalars_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, IsScalarTower.algebraMap_smul] at h
  exact h

/-- Scalar multiplication on absolute forms only acts degree by degree. -/
def absoluteAction (a : K) (q : ℕ) : (absolute R U b).X q ⟶ (absolute R U b).X q :=
  shQ.map (absMul R U b a q)

theorem absoluteAction_proj (a : K) (q : ℕ) :
    absoluteAction R U b a q ≫ (sequence R U b).g.f q =
      (sequence R U b).g.f q ≫ (scalarRelative R U b a).f q := by
  change shQ.map (absMul R U b a q) ≫ shQ.map (projP R U b q) =
    shQ.map (projP R U b q) ≫ shQ.map (scalarRelativeP R U b a q)
  rw [← Functor.map_comp, ← Functor.map_comp, absMul_proj]

theorem absoluteAction_dz (a : K) (q : ℕ) :
    (dz R U b).f (q+1) ≫ absoluteAction R U b a (q+1) =
      (scalarRelative R U b a).f q ≫ (dz R U b).f (q+1) := by
  change shQ.map (dzP R U b q) ≫ shQ.map (absMul R U b a (q+1)) =
    shQ.map (scalarRelativeP R U b a q) ≫ shQ.map (dzP R U b q)
  rw [← Functor.map_comp, ← Functor.map_comp, absMul_dz]

theorem absoluteAction_d (a : K) (q : ℕ) :
    absoluteAction R U b a q ≫ (absolute R U b).d q (q+1) =
      (absolute R U b).d q (q+1) ≫ absoluteAction R U b a (q+1) +
      (show (absolute R U b).X q ⟶ (absolute R U b).X (q+1) from
      (sequence R U b).g.f q ≫ (scalarRelative R U b (rationalParameter.deriv a)).f q ≫
        (dz R U b).f (q+1)) := by
  rw [show (absolute R U b).d q (q+1) = _ from sheafComplex_d (lower R) U b q]
  change shQ.map (absMul R U b a q) ≫ shQ.map (differential (lower R) U b q) =
    shQ.map (differential (lower R) U b q) ≫ shQ.map (absMul R U b a (q+1)) +
      shQ.map (projP R U b q) ≫ shQ.map (scalarRelativeP R U b (rationalParameter.deriv a) q) ≫ shQ.map (dzP R U b q)
  rw [← Functor.map_comp, absMul_d, Functor.map_add]
  simp only [Functor.map_comp]


private abbrev emb := ComplexShape.embeddingUpNat

/-- The lift of multiplication to the absolute graded object, with defect
controlled by multiplication by the derivative of the coefficient. -/
def scalarLift (a : K) :
    GradedLift ((sequence R U b).map (emb.extendFunctor _))
      (extendMap (delayMap (scalarRelative R U b a)) emb)
      (extendMap (scalarRelative R U b a) emb)
      (extendMap (scalarRelative R U b (rationalParameter.deriv a)) emb ≫
        (shiftDelayIso (relative R U b)).inv) := by
  refine extendLift (dz R U b) (proj R U b) (sequence R U b).zero (scalarRelative R U b a)
    (scalarRelative R U b (rationalParameter.deriv a)) (absoluteAction R U b a)
    ?_ (absoluteAction_proj R U b a) (absoluteAction_d R U b a)
  intro n
  cases n with
  | zero => exact (Limits.isZero_zero _).eq_of_src _ _
  | succ n => exact absoluteAction_dz R U b a n

/-- Connecting endomorphism for any exact logarithmic Katz–Oda sequence. -/
def boundaryOfExact (h : (sequence R U b).ShortExact) (q : ℤ) :
    hypercohomology (relative R U b) q ⟶ hypercohomology (relative R U b) q :=
  HypercohomologyExact.boundary (DerivedOpenDirectImage.sections ℚ X) q h
    (shiftDelayIso (relative R U b))

/-- Action induced on the ℚ-vector space by a rational function. -/
abbrev scalarOnCohomology (a : K) (q : ℤ) :
    hypercohomology (relative R U b) q ⟶ hypercohomology (relative R U b) q :=
  (HypercohomologyExact.derivedGroup (DerivedOpenDirectImage.sections ℚ X) q).map
    (scalarRelative R U b a)

/-- The connecting map is a derivation for the given scalar action. -/
theorem boundaryOfExact_leibniz (h : (sequence R U b).ShortExact) (a : K) (q : ℤ) :
    scalarOnCohomology R U b a q ≫ boundaryOfExact R U b h q =
      boundaryOfExact R U b h q ≫ scalarOnCohomology R U b a q +
        scalarOnCohomology R U b (rationalParameter.deriv a) q :=
  HypercohomologyExact.boundary_leibniz h (shiftDelayIso (relative R U b))
    (scalarLift R U b a) (delayMap_natural (scalarRelative R U b a))
    (DerivedOpenDirectImage.sections ℚ X) q

end
end BinomialPowerSums.DivisorialLog.RingComplex
