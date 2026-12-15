import BinomialPowerSums.ComparisonPositiveLie
import BinomialPowerSums.KatzOdaAffineSplitting
import BinomialPowerSums.HypercohomologySplitting
import BinomialPowerSums.KatzOdaConnection

/-! # The Lie derivative on the affine de Rham sheaf

The operation on exterior powers is natural under differential algebra
maps. On the affine scheme it therefore sheafifies and computes the
Katz–Oda connecting homomorphism in every degree.
-/

namespace BinomialPowerSums.AffineComparison

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace UniversalExterior
open KaehlerDifferential RelativePeriodAlgebra AffineRegular ParameterCotangent
open PeriodSubquotient VectorSheafScalars
open scoped ExteriorAlgebra Differential
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2500] AffineKatzOda.rationalTower
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

variable {A : Type} [CommRing A] [Algebra K A] (P : Derivation ℤ A A)
  (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′)

private instance (U : Opens (PrimeSpectrum.Top A)) : Algebra ℚ (Sections U) :=
  ((algebraMap K (Sections U)).comp (algebraMap ℚ K)).toAlgebra

theorem lie_natural [Algebra ℚ A] {B : Type} [CommRing B] [Algebra K B] [Algebra ℚ B]
    (Q : Derivation ℤ B B) (hQ : ∀ r : K, Q (algebraMap K B r) = algebraMap K B r′)
    (f : A →ₐ[K] B) (hf : ∀ x, f (P x) = Q (f x)) (n : ℕ) :
    (lie P hP n).Horizontal (lie Q hQ n) (pullForm f n) := by
  intro x
  let g := f.restrictScalars ℚ
  have hs (j) (y : Rel A j) :
      pullForm g j (spatialSection P hP j y) =
        spatialSection Q hQ j (pullForm f j y) :=
    LinearMap.congr_fun (spatialSection_natural P hP Q hQ f hf j) y
  have hz (y : Rel A n) : pullForm g (n+1) (canonicalWedgeDz n y) =
      canonicalWedgeDz n (pullForm f n y) :=
    LinearMap.congr_fun (canonicalWedgeDz_natural f n) y
  have hdr (y : Rel A n) : pullForm f (n+1) (deRhamDifferential n y) =
      deRhamDifferential n (pullForm f n y) :=
    LinearMap.congr_fun (pullForm_d f n) y
  have hda (y : Abs A n) : pullForm g (n+1) (deRhamDifferential n y) =
      deRhamDifferential n (pullForm g n y) :=
    LinearMap.congr_fun (pullForm_d g n) y
  have h := hda (spatialSection P hP n x)
  rw [hs n,lie_defect P hP x,lie_defect Q hQ (pullForm f n x),map_add,hs (n+1),hdr,hz] at h
  exact (Function.LeftInverse.injective (f := canonicalWedgeDz (A := B) n)
    (g := normal Q n) (fun y => normal_dz Q hQ y)) (add_left_cancel h)

private abbrev res := ModuleCat.restrictScalars (algebraMap ℚ K)
private abbrev V (A : Type) [CommRing A] [Algebra K A] := affineAlgebras K A
private abbrev absV (A : Type) [CommRing A] [Algebra K A] := V A ⋙ lowerAlgebras ℚ K
private abbrev relP (A : Type) [CommRing A] [Algebra K A] (q : ℕ) := formPresheaf (V A) q ⋙ res
private abbrev relD (A : Type) [CommRing A] [Algebra K A] (q : ℕ) :=
  Functor.whiskerRight (presheafDifferential (V A) q) res
private abbrev dzP (A : Type) [CommRing A] [Algebra K A] (q : ℕ) :
    relP A q ⟶ UniversalExterior.formPresheaf (absV A) (q+1) :=
  Functor.whiskerLeft (V A) (wedgeDzNat q)
private abbrev rel (A : Type) [CommRing A] [Algebra K A] := relativeOverBase (k := ℚ) (V A)
private abbrev Sh (A : Type) [CommRing A] :=
  presheafToSheaf (Opens.grothendieckTopology (PrimeSpectrum.Top A)) (ModuleCat.{0} ℚ)

def liePresheaf (q : ℕ) : relP A q ⟶ relP A q where
  app U :=
    let d : (relP A q).obj U →+ (relP A q).obj U :=
      (lie (sectionDerivation P U.unop) (sectionParameter_rule P hP U.unop) q).deriv
    ModuleCat.ofHom (X := (relP A q).obj U) (Y := (relP A q).obj U)
      { toFun := d
        map_add' := map_add d
        map_smul' := fun c x => map_rat_smul d c x }
  naturality U W f := ModuleCat.hom_ext <| LinearMap.ext fun x =>
    (lie_natural _ (sectionParameter_rule P hP U.unop) _ (sectionParameter_rule P hP W.unop)
      (restrictAlg («K» := K) f.unop) (sectionDerivation_res P f.unop) q x).symm

/-- A global morphism of complexes over ℚ computing parameter differentiation. -/
def lieSheaf : rel A ⟶ rel A :=
  CochainComplex.ofHom (fun n => (Sh A).map (liePresheaf P hP n)) fun n => by
    have h : liePresheaf P hP n ≫ relD A n = relD A n ≫ liePresheaf P hP (n+1) := by
      apply NatTrans.ext
      funext U
      exact ModuleCat.hom_ext <| LinearMap.ext fun x =>
        lie_d _ (sectionParameter_rule P hP U.unop) n x
    rw [show (rel A).d n (n+1) = (Sh A).map (relD A n) by apply CochainComplex.of_d,
      ← Functor.map_comp, ← Functor.map_comp, h]

theorem lieSheaf_defect (q : ℕ) :
    sectionLift P hP q ≫ (fromAlgebraPresheaf (absV A)).d q (q+1) =
      (rel A).d q (q+1) ≫ sectionLift P hP (q+1) +
        (lieSheaf P hP).f q ≫ (dzInclusion (V A)).f (q+1) := by
  have h : sectionLiftP P hP q ≫ presheafDifferential (absV A) q =
      relD A q ≫ sectionLiftP P hP (q+1) + liePresheaf P hP q ≫ dzP A q := by
    apply NatTrans.ext
    funext U
    exact ModuleCat.hom_ext <| LinearMap.ext fun x =>
      lie_defect _ (sectionParameter_rule P hP U.unop) x
  rw [fromAlgebraPresheaf_d,show (rel A).d q (q+1) = (Sh A).map (relD A q)
    by apply CochainComplex.of_d]
  change (Sh A).map (sectionLiftP P hP q) ≫
    (Sh A).map (presheafDifferential (absV A) q) =
    (Sh A).map (relD A q) ≫ (Sh A).map (sectionLiftP P hP (q+1)) +
    (Sh A).map (liePresheaf P hP q) ≫ (Sh A).map (dzP A q)
  rw [← Functor.map_comp,← Functor.map_comp,← Functor.map_comp,h,Functor.map_add]

theorem boundary_eq_lie (h : (katzOdaSequence (V A)).ShortExact) (q : ℤ) :
    katzOdaBoundaryOfExact h q = (hyperFunctor ℚ (PrimeSpectrum.Top A) q).map (lieSheaf P hP) :=
  HypercohomologyExact.boundary_of_splitting h (sectionLift P hP)
    (sectionLift_proj P hP) (lieSheaf P hP) (lieSheaf_defect P hP) _ q

end
end BinomialPowerSums.AffineComparison
