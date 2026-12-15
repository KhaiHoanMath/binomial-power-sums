import BinomialPowerSums.ComparisonPositiveCycles
import BinomialPowerSums.KatzOdaPresheafIso

/-! # The affine Gauss–Manin comparison in every positive degree

For every smooth affine K-algebra and every lift of d/dz, the quotient
of algebraic cycles by boundaries with its Lie connection is horizontally
isomorphic to the intrinsic Gauss–Manin connection on Spec A. No choice
of étale coordinates or of a global cotangent basis is required.
-/

namespace BinomialPowerSums.AffineComparison

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace UniversalExterior
open KaehlerDifferential RelativePeriodAlgebra AffineRegular ParameterCotangent
open PeriodSubquotient VectorSheafScalars FaceStratumCech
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

private abbrev T (A : Type) [CommRing A] := PrimeSpectrum.Top A
private abbrev V (A : Type) [CommRing A] [Algebra K A] := affineAlgebras K A
private abbrev forms (A : Type) [CommRing A] [Algebra K A] := fromAlgebraPresheaf (V A)
private abbrev e (A : Type) [CommRing A] [Algebra K A] := relativeOverBaseIso (k := ℚ) (V A)
private abbrev π (A : Type) [CommRing A] [Algebra K A] :=
  Spec.map (CommRingCat.ofHom (algebraMap K A))

variable [Algebra ℚ A]

/-- The action of the lift on the quotient of cycles in degree n+1. -/
def algebraConnection (n : ℕ) : Connection K (cohom A n) :=
  cohomologyConnection (lie P hP n) (lie P hP (n+1)) (lie P hP (n+2)) (d A n) (d A (n+1))
    (lie_d P hP n) (lie_d P hP (n+1))

private theorem on_cycles (hs : (katzOdaSequence (V A)).ShortExact)
    (q : ℕ) (x : LinearMap.ker (d A q)) :
    (katzOdaConnectionOfExact hs q).deriv (cycleClassMap (forms A) q (cycle q x)) =
      cycleClassMap (forms A) q (cycle q ⟨(lie P hP q).deriv x.val,
        (lie_d P hP q).ker_stable _ x.2⟩) := by
  let H := hyperFunctor ℚ (T A) q
  let r := restrictHyperIso ℚ K (T A) q (forms A)
  let y : LinearMap.ker (d A q) :=
    ⟨(lie P hP q).deriv x.val,(lie_d P hP q).ker_stable _ x.2⟩
  have h : H.map (restrictedLie P hP) (r.hom (cycleClassMap (forms A) q (cycle q x))) =
      r.hom (cycleClassMap (forms A) q (cycle q y)) := by
    apply restrictHyperIso_cycleClassMap
    rw [cycle_section,cycle_section]
    exact globalIso_lie P hP q x.val
  have he : (relativeHyperIso (V A) q).hom ≫ katzOdaBoundaryOfExact hs q ≫
      (relativeHyperIso (V A) q).inv = r.hom ≫ H.map (restrictedLie P hP) ≫ r.inv := by
    rw [boundary_eq_lie P hP hs]
    change (r.hom ≫ H.map (e A).inv) ≫ H.map (lieSheaf P hP) ≫
      (H.map (e A).hom ≫ r.inv) = _
    rw [restrictedLie,Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc,
      Category.assoc]
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom he) _).trans
    ((congrArg r.inv h).trans (Iso.hom_inv_id_apply r _))

theorem positiveEquiv_horizontal (hs : (katzOdaSequence (V A)).ShortExact) (n : ℕ) :
    (algebraConnection P hP n).Horizontal (katzOdaConnectionOfExact hs (n+1 : ℕ))
      (positiveEquiv A n).toLinearMap := by
  intro x
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hx := on_cycles P hP hs (n+1) x
  rw [cycle_class,cycle_class] at hx
  exact hx.symm

variable [Smooth (π A)]

/-- The affine comparison with the actual structure morphism. -/
def affineEquiv (A : Type) [CommRing A] [Algebra K A] (n : ℕ) :
    cohom A n ≃ₗ[K] DivisorialLog.hypercohomology (sheafDeRhamComplex (π A)) (n+1 : ℕ) :=
  (positiveEquiv A n).trans
    (((hyperFunctor K (T A) (n+1 : ℕ)).mapIso
      (algebraPresheafComplexIso (affineAlgebrasIso K A))).symm.toLinearEquiv)

theorem affineEquiv_horizontal (n : ℕ) :
    (algebraConnection P hP n).Horizontal (gaussManinConnection (π A) (n+1 : ℕ))
      (affineEquiv A n).toLinearMap := by
  let i := affineAlgebrasIso K A
  let h := katzOdaSequence_shortExact (π A)
  let hs := ShortComplex.shortExact_of_iso (katzOdaSequenceIso i) h
  let g := ((hyperFunctor K (T A) (n+1 : ℕ)).mapIso (algebraPresheafComplexIso i)).toLinearEquiv
  have hg : (gaussManinConnection (π A) (n+1 : ℕ)).Horizontal
      (katzOdaConnectionOfExact hs (n+1 : ℕ)) g.toLinearMap :=
    katzOdaConnectionOfExact_iso i h hs _
  intro x
  apply g.injective
  change g (g.symm (positiveEquiv A n ((algebraConnection P hP n).deriv x))) =
    g ((gaussManinConnection (π A) (n+1 : ℕ)).deriv (g.symm (positiveEquiv A n x)))
  rw [g.apply_symm_apply, show g ((gaussManinConnection (π A) (n+1 : ℕ)).deriv
    (g.symm (positiveEquiv A n x))) = (katzOdaConnectionOfExact hs (n+1 : ℕ)).deriv
      (g (g.symm (positiveEquiv A n x))) from hg _,g.apply_symm_apply]
  exact positiveEquiv_horizontal P hP hs n x

end
end BinomialPowerSums.AffineComparison
