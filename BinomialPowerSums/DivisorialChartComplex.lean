import BinomialPowerSums.DivisorialLogLocalTerms
import Mathlib.Algebra.Homology.QuasiIso

/-! # The logarithmic comparison on rings of an open and its puncture
The cochain map on the two rings of functions identifies with evaluation of
the global presheaf map whenever sheafification of punctured forms is
invertible on this open. All identification maps are induced by the unit.
-/
namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite GeneratedFormSheaf UniversalExterior KaehlerDifferential
open scoped ExteriorAlgebra
noncomputable section
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (U : Opens X)
set_option backward.isDefEq.respectTransparency false

private abbrev F := onComplement p U
private abbrev D := onComplementD p U
private abbrev G := fun m => generators p U m m
private abbrev base := SchemeForms.regularAlgebras p
abbrev preLogComplex := CochainComplex.of (presheaf (F p U) (D p U) (G p U)) (differential (F p U) (D p U) (G p U))
  (differential_squared _ _ _ (onComplementD_squared p U))
abbrev prePuncturedComplex := CochainComplex.of (F p U) (D p U) (onComplementD_squared p U)

def preLogInclusion : preLogComplex p U ⟶ prePuncturedComplex p U :=
  CochainComplex.ofHom (fun n => GeneratedFormSheaf.inclusion (F p U) (D p U) (G p U) n) (fun n => by
    rw [show (preLogComplex p U).d n (n+1) = _ from CochainComplex.of_d ..,
      show (prePuncturedComplex p U).d n (n+1) = _ from CochainComplex.of_d ..]
    rfl)

theorem sheafify_preLogInclusion :
    ((sheafify (K := K) (X := TopCat.of X)).mapHomologicalComplex (ComplexShape.up ℕ)).map (preLogInclusion p U) = logarithmicInclusion p U := by
  ext n : 1
  rfl

variable (V : (Opens X)ᵒᵖ)
private abbrev S := (base p).obj (puncturedOpen U V)
private abbrev E := (evaluation (Opens (TopCat.of X))ᵒᵖ (ModuleCat.{u} K)).obj V
private instance eval_zero : (E (K := K) V).PreservesZeroMorphisms where map_zero _ _ := rfl

private abbrev W (n : ℕ) := ringWeight (toPuncturedRing p U V) n n

private def localD (n : ℕ) : W p U V n →ₗ[K] W p U V (n+1) :=
  ((deRhamDifferential (A := K) (B := S p U V) n).comp (W p U V n).subtype).codRestrict _
    (fun x => by
      let A := (base p).obj V
      let f := toPuncturedRing p U V
      let : Algebra A (S p U V) := f.toRingHom.toAlgebra
      let : IsScalarTower K A (S p U V) := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
      let v := fun a : {a : A // IsUnit (f a)} => a.property.unit
      exact (ringWeight_mono f (n+1) (Nat.le_succ n)) (LogBoundary.universalD_weight (A := A) v n n x.property))

def localLogComplex := CochainComplex.of (fun n => ModuleCat.of K (W p U V n))
    (fun n => ModuleCat.ofHom (localD p U V n)) (fun n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact LinearMap.congr_fun (deRhamDifferential_comp_deRhamDifferential (A := K) (B := S p U V) n) x.1)

def localPuncturedComplex := CochainComplex.of (fun n => ModuleCat.of K (⋀[S p U V]^n Ω[S p U V⁄K]))
    (fun n => ModuleCat.ofHom (deRhamDifferential (A := K) n)) (fun n => ModuleCat.hom_ext
      (deRhamDifferential_comp_deRhamDifferential (A := K) (B := S p U V) n))

private theorem localLog_d (n : ℕ) : (localLogComplex p U V).d n (n+1) =
    ModuleCat.ofHom (localD p U V n) := by apply CochainComplex.of_d

private theorem localPunctured_d (n : ℕ) : (localPuncturedComplex p U V).d n (n+1) =
    ModuleCat.ofHom (deRhamDifferential (A := K) (B := S p U V) n) := by apply CochainComplex.of_d

def localLogInclusion : localLogComplex p U V ⟶ localPuncturedComplex p U V :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (W p U V n).subtype) (fun n => by
    rw [localLog_d p U V n,
      localPunctured_d p U V n]
    rfl)

private theorem eta_d (n : ℕ) (a : ⋀[S p U V]^n Ω[S p U V⁄K]) :
    (onComplementD p U n).app V (puncturedUnit p U n V a) =
      puncturedUnit p U (n+1) V (deRhamDifferential (A := K) n a) :=
  (congrArg (fun g : (formPresheaf (base p) n).obj (puncturedOpen U V) ⟶ _ => g a)
    (NatTrans.congr_app (toSheafify_naturality _ (presheafDifferential (base p) n)) (puncturedOpen U V))).symm

variable (h : ∀ n, IsIso (puncturedUnit p U n V))

def localLogIso : localLogComplex p U V ≅ ((E (K := K) V).mapHomologicalComplex _).obj (preLogComplex p U) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n => (fullTermEquiv p U n V
    ((ModuleCat.mono_iff_injective _).mp (by have := h n; infer_instance))).toModuleIso) ?_
  rintro n j rfl
  change _ ≫ ((preLogComplex p U).d n (n+1)).app V = (localLogComplex p U V).d n (n+1) ≫ _
  rw [show (preLogComplex p U).d n (n+1) = _ from CochainComplex.of_d .., localLog_d]
  exact ModuleCat.hom_ext (LinearMap.ext (fun x => Subtype.ext (eta_d p U V n x.val)))

def localPuncturedIso : localPuncturedComplex p U V ≅ ((E (K := K) V).mapHomologicalComplex _).obj (prePuncturedComplex p U) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n => by have := h n; exact asIso (puncturedUnit p U n V)) ?_
  rintro n j rfl
  change _ ≫ ((prePuncturedComplex p U).d n (n+1)).app V = (localPuncturedComplex p U V).d n (n+1) ≫ _
  rw [show (prePuncturedComplex p U).d n (n+1) = _ from CochainComplex.of_d ..,
    localPunctured_d p U V n]
  exact ModuleCat.hom_ext (LinearMap.ext (eta_d p U V n))

include h in
/-- On such opens the canonical inclusion itself has the same cohomology test
as the map on the two rings of functions. -/
theorem localLogComparison_iff : QuasiIso (localLogInclusion p U V) ↔
    QuasiIso (((E (K := K) V).mapHomologicalComplex _).map (preLogInclusion p U)) := by
  apply quasiIso_iff_of_arrow_mk_iso
  refine Arrow.isoMk (localLogIso p U V h) (localPuncturedIso p U V h) ?_
  ext n : 1
  rfl

end
end BinomialPowerSums.DivisorialLog
