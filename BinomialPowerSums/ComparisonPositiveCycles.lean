import BinomialPowerSums.ComparisonPositiveSections
import BinomialPowerSums.ModuleCochainCohomology

/-! # The cycle description of affine de Rham hypercohomology

In positive degree this is the actual quotient of closed forms over
the algebra by differentials of forms over the algebra. The last lemma
identifies the comparison on each representative.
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
private abbrev C (A : Type) [CommRing A] [Algebra K A] := globalComplex (forms A)
private abbrev δ (A : Type) [CommRing A] [Algebra K A] (q : ℕ) := ((C A).d q (q+1)).hom
private abbrev sec (A : Type) [CommRing A] [Algebra K A] (q : ℕ) : Rel A q ≃ₗ[K] (C A).X q :=
  (globalIso A q).toLinearEquiv

abbrev d (A : Type) [CommRing A] [Algebra K A] (q : ℕ) := deRhamDifferential (A := K) (B := A) q

/-- Relative algebraic de Rham cohomology in degree n+1. -/
abbrev cohom (A : Type) [CommRing A] [Algebra K A] (n : ℕ) := LinearCohom (d A n) (d A (n+1))

private theorem sec_d (q : ℕ) (x : Rel A q) :
    δ A q (sec A q x) = sec A (q+1) (d A q x) := globalIso_d q x

private def cycleEquiv (q : ℕ) : LinearMap.ker (d A q) ≃ₗ[K] LinearMap.ker (δ A q) where
  toFun x := ⟨sec A q x, by
    change δ A q (sec A q x.val) = 0
    rw [sec_d,show d A q x.val = 0 from x.2,map_zero]⟩
  invFun x := ⟨(sec A q).symm x, by
    change d A q ((sec A q).symm x.val) = 0
    apply (sec A (q+1)).injective
    rw [← sec_d,LinearEquiv.apply_symm_apply,map_zero]
    exact x.2⟩
  left_inv x := Subtype.ext ((sec A q).symm_apply_apply x.1)
  right_inv x := Subtype.ext ((sec A q).apply_symm_apply x.1)
  map_add' x y := Subtype.ext (map_add (sec A q) x.1 y.1)
  map_smul' a x := Subtype.ext (map_smul (sec A q) a x.1)

private def compareQuotients {U V W U' V' W' : Type}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    (i : U →ₗ[K] V) (j : V →ₗ[K] W) (i' : U' →ₗ[K] V') (j' : V' →ₗ[K] W')
    (g : U ≃ₗ[K] U') (h : V ≃ₗ[K] V') (e : LinearMap.ker j ≃ₗ[K] LinearMap.ker j')
    (he : ∀ x : LinearMap.ker j, (e x).val = h x.val) (hd : ∀ y, i' (g y) = h (i y)) :
    LinearCohom i j ≃ₗ[K] LinearCohom i' j' := by
  refine Submodule.Quotient.equiv _ _ e ?_
  ext a
  constructor
  · rintro ⟨z,⟨x,hx⟩,rfl⟩
    exact ⟨g x,(hd x).trans ((congrArg h hx).trans (he z).symm)⟩
  · rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := e.surjective a
    obtain ⟨y,rfl⟩ := g.surjective x
    refine ⟨z,⟨y,h.injective ?_⟩,rfl⟩
    exact (hd y).symm.trans (hx.trans (he z))

private def classEquiv (n : ℕ) : cohom A n ≃ₗ[K] LinearCohom (δ A n) (δ A (n+1)) :=
  compareQuotients (d A n) (d A (n+1)) (δ A n) (δ A (n+1)) (sec A n)
    (sec A (n+1)) (cycleEquiv (A := A) (n+1)) (fun _ => rfl) (sec_d n)

private def globalPositiveIso (n : ℕ) :
    ModuleCat.of K (LinearCohom (δ A n) (δ A (n+1))) ≅
      AffineRegular.hypercohomology (forms A) (n+1 : ℕ) := by
  let Y := C A
  let S := Y.sc' n (n+1) (n+2)
  have : IsIso (comparisonOnCohomology (forms A) (n+1 : ℕ)) := affine_comparison _
  exact (moduleCatLinearCohomIso S).symm ≪≫ (Y.homologyIsoSc' n (n+1) (n+2)
    (by simp) (by simp)).symm ≪≫ (ordinarySectionsCohomologyIso (forms A) (n+1)).symm ≪≫
      asIso (comparisonOnCohomology (forms A) (n+1 : ℕ))

def positiveEquiv (A : Type) [CommRing A] [Algebra K A] (n : ℕ) : cohom A n ≃ₗ[K]
    AffineRegular.hypercohomology (forms A) (n+1 : ℕ) :=
  (classEquiv n).trans (globalPositiveIso n).toLinearEquiv

private def kerCycles (q : ℕ) :
    ModuleCat.of K (LinearMap.ker (δ A q)) ≅ (C A).cycles q :=
  ((C A).sc' (q-1) q (q+1)).moduleCatCyclesIso.symm ≪≫
    ((C A).cyclesIsoSc' (q-1) q (q+1) (by cases q <;> simp) (by simp)).symm

def cycle (q : ℕ) (x : LinearMap.ker (d A q)) : (C A).cycles q :=
  (kerCycles q).hom (cycleEquiv q x)

theorem cycle_section (q : ℕ) (x : LinearMap.ker (d A q)) :
    (C A).iCycles q (cycle q x) = (globalIso A q).hom x.val := by
  let S := (C A).sc' (q-1) q (q+1)
  have h : (kerCycles q).hom ≫ (C A).iCycles q = S.moduleCatLeftHomologyData.i := by
    rw [kerCycles,Iso.trans_hom,Iso.symm_hom,Iso.symm_hom,Category.assoc,
      HomologicalComplex.cyclesIsoSc'_inv_iCycles,ShortComplex.moduleCatCyclesIso_inv_iCycles]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (cycleEquiv q x)

theorem cycle_class (n : ℕ) (x : LinearMap.ker (d A (n+1))) :
    cycleClassMap (forms A) (n+1) (cycle (n+1) x) =
      positiveEquiv A n (Submodule.Quotient.mk x) := by
  let S := (C A).sc' n (n+1) (n+2)
  let y := cycleEquiv (n+1) x
  have h₁ := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((C A).π_homologyIsoSc'_inv n (n+1) (n+2) (by simp) (by simp))) (S.moduleCatCyclesIso.inv y)
  have h₂ : S.homologyπ (S.moduleCatCyclesIso.inv y) =
      (moduleCatLinearCohomIso S).inv (Submodule.Quotient.mk y) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom S.moduleCatCyclesIso_inv_π) y
  exact congrArg (((ordinarySectionsCohomologyIso (forms A) (n+1)).inv ≫
    comparisonOnCohomology (forms A) (n+1 : ℕ)).hom)
    (h₁.symm.trans (congrArg ((C A).homologyIsoSc' n (n+1) (n+2) (by simp) (by simp)).inv h₂))

end
end BinomialPowerSums.AffineComparison
