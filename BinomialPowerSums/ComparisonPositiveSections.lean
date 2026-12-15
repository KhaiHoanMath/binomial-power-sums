import BinomialPowerSums.ComparisonPositiveSheaf
import BinomialPowerSums.ComparisonPositiveCech
import BinomialPowerSums.VectorSheafCycleClasses

/-! # Sections of the affine scheme

Global sections of the sheafified complex agree with exterior powers
over the original algebra. The comparison respects both the de Rham
differentials and the maps obtained by restricting scalars to ℚ.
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

private abbrev T (A : Type) [CommRing A] := PrimeSpectrum.Top A
private abbrev V (A : Type) [CommRing A] [Algebra K A] := affineAlgebras K A
private abbrev forms (A : Type) [CommRing A] [Algebra K A] := fromAlgebraPresheaf (V A)
private abbrev C (A : Type) [CommRing A] [Algebra K A] := globalComplex (forms A)
private abbrev R (A : Type) [CommRing A] := restrictVectorSheaves ℚ K (T A)
private abbrev J (A : Type) [CommRing A] := Opens.grothendieckTopology (T A)
private abbrev res := ModuleCat.restrictScalars (algebraMap ℚ K)
private abbrev cmp (A : Type) [CommRing A] [Algebra K A] := relativeOverBaseIso (k := ℚ) (V A)
private abbrev S (A : Type) [CommRing A] := Sections (⊤ : Opens (T A))
private instance : IsScalarTower K A (S A) := IsScalarTower.of_algebraMap_eq fun _ => rfl
private abbrev η (A : Type) [CommRing A] [Algebra K A] (q : ℕ) :=
  (toSheafify (J A) (UniversalExterior.formPresheaf (V A) q)).app (op ⊤)

private def globals (A : Type) [CommRing A] [Algebra K A] : A ≃ₐ[K] S A :=
  AlgEquiv.ofBijective (IsScalarTower.toAlgHom K A (S A))
    StructureSheaf.algebraMap_obj_top_bijective

private theorem unit_iso (q : ℕ) : IsIso (η A q) := by
  have h : IsIso ((toSheafify (J A) (UniversalExterior.formPresheaf (V A) q)).app
      (op (PrimeSpectrum.basicOpen (1 : A)))) :=
    isIso_toSheafify_exterior_basic («K» := K) (1 : A) q
  rw [PrimeSpectrum.basicOpen_one] at h
  exact h

private def globalAlgIso (A : Type) [CommRing A] [Algebra K A] :
    CommAlgCat.of K A ≅ (V A).obj (op ⊤) :=
  CommAlgCat.isoMk (show CommAlgCat.of K A ≃ₐ[K] (V A).obj (op ⊤) from globals A)

def globalIso (A : Type) [CommRing A] [Algebra K A] (q : ℕ) :
    ModuleCat.of K (Rel A q) ≅ (C A).X q := by
  have : IsIso (η A q) := unit_iso q
  let a := (formFunctor K q).mapIso (globalAlgIso A)
  let b := asIso (η A q)
  change (formFunctor K q).obj (CommAlgCat.of K A) ≅
    (sheafify (J A) (UniversalExterior.formPresheaf (V A) q)).obj (op ⊤)
  exact a ≪≫ b

theorem globalIso_apply (q : ℕ) (x : Rel A q) :
    (globalIso A q).hom x = η A q (pullForm (globals A).toAlgHom q x) := rfl

theorem globalIso_d (q : ℕ) (x : Rel A q) :
    (C A).d q (q+1) ((globalIso A q).hom x) =
      (globalIso A (q+1)).hom (deRhamDifferential q x) := by
  have h : η A q ≫ ((forms A).d q (q+1)).hom.app (op ⊤) =
      (presheafDifferential (V A) q).app (op ⊤) ≫ η A (q+1) := by
    unfold forms
    rw [fromAlgebraPresheaf_d]
    exact (congrArg (fun m => m.app (op ⊤))
      (toSheafify_naturality (J A) (presheafDifferential (V A) q))).symm
  rw [globalIso_apply,globalIso_apply]
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h)
    (pullForm (globals A).toAlgHom q x)).trans ?_
  exact congrArg (η A (q+1)) (LinearMap.congr_fun (pullForm_d (globals A).toAlgHom q).symm x)

private abbrev restricted (A : Type) [CommRing A] [Algebra K A] :=
  ((R A).mapHomologicalComplex (.up ℕ)).obj (forms A)

/-- Differentiation transported to the relative complex with scalars
restricted after sheafification. -/
def restrictedLie : restricted A ⟶ restricted A :=
  (cmp A).inv ≫ lieSheaf P hP ≫ (cmp A).hom

private abbrev relP (A : Type) [CommRing A] [Algebra K A] (q : ℕ) :=
  UniversalExterior.formPresheaf (V A) q ⋙ res
private abbrev η' (A : Type) [CommRing A] [Algebra K A] (q : ℕ) :=
  (toSheafify (J A) (relP A q)).app (op ⊤)

private theorem cmp_unit (q : ℕ) (x : Rel (S A) q) :
    ((cmp A).hom.f q).hom.app (op ⊤) (η' A q x) = η A q x := by
  have h : toSheafify (J A) (relP A q) ≫ ((cmp A).hom.f q).hom =
      Functor.whiskerRight (toSheafify (J A) (UniversalExterior.formPresheaf (V A) q)) res :=
    sheafComposeNatTrans_fac (J A) res (sheafificationAdjunction (J A) (ModuleCat K))
      (sheafificationAdjunction (J A) (ModuleCat ℚ)) (UniversalExterior.formPresheaf (V A) q)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (congrArg (fun m => m.app (op ⊤)) h)) x

private theorem lie_unit (q : ℕ) (x : Rel (S A) q) :
    ((restrictedLie P hP).f q).hom.app (op ⊤) (η A q x) =
      η A q ((lie _ (sectionParameter_rule P hP ⊤) q).deriv x) := by
  have h : η' A q ≫ ((lieSheaf P hP).f q).hom.app (op ⊤) =
      (liePresheaf P hP q).app (op ⊤) ≫ η' A q :=
    (congrArg (fun m => m.app (op ⊤))
      (toSheafify_naturality (J A) (liePresheaf P hP q))).symm
  have he : (cmp A).hom ≫ restrictedLie P hP = lieSheaf P hP ≫ (cmp A).hom := by
    rw [restrictedLie,Iso.hom_inv_id_assoc]
  rw [← cmp_unit q x,← cmp_unit q]
  refine (congrArg (fun m => (m.f q).hom.app (op ⊤) (η' A q x)) he).trans ?_
  exact congrArg (((cmp A).hom.f q).hom.app (op ⊤)) (LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom h) x)

theorem globalIso_lie [Algebra ℚ A] (q : ℕ) (x : Rel A q) :
    ((restrictedLie P hP).f q).hom.app (op ⊤) ((globalIso A q).hom x) =
      (globalIso A q).hom ((lie P hP q).deriv x) := by
  rw [globalIso_apply,globalIso_apply,lie_unit]
  exact congrArg (η A q) (lie_natural P hP _ (sectionParameter_rule P hP ⊤)
    (globals A).toAlgHom (fun x => (sectionDerivation_algebraMap P ⊤ x).symm) q x).symm

end
end BinomialPowerSums.AffineComparison
