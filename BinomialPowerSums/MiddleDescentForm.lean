import BinomialPowerSums.DixonUniversalProperClass
import BinomialPowerSums.DeRhamChangeOfBaseField

/-! # From a regular one-form to its exterior representative

Given a global regular differential with prescribed expression a db on
an open, produce a section of the canonical de Rham complex whose
restriction is the sheafification of the corresponding exterior form.
-/
namespace BinomialPowerSums.MiddleDescent
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace KaehlerDifferential
open UniversalExterior ProductLogResidue.SplitLaurent SchemeForms
open scoped ExteriorAlgebra
noncomputable section
universe u
variable {K A B : Type u} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev ε (A : Type u) [CommRing A] [Algebra K A] :=
  (exteriorPower.oneEquiv A Ω[A⁄K]).restrictScalars K

private theorem one_natural (f : A →ₐ[K] B) (w : ⋀[A]^1 Ω[A⁄K]) :
    ε B (pullForm f 1 w) = pullOne f (ε A w) := by
  have h := ext_on_exact_generators (K:=K)
    ((ε B).toLinearMap.comp (pullForm f 1)).toAddMonoidHom
    ((pullOne f).comp (ε A).toLinearMap).toAddMonoidHom (fun a v => by
      change exteriorPower.oneEquiv B _ (pullForm f 1 (a • exactWedge K v)) =
        pullOne f (exteriorPower.oneEquiv A _ (a • exactWedge K v))
      rw [pull_exactWedge,exactWedge,exactWedge,map_smul,map_smul,
        exteriorPower.oneEquiv_ιMulti,exteriorPower.oneEquiv_ιMulti,pullOne_smul,pullOne_D]
      rfl)
  exact DFunLike.congr_fun h w

variable {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K))
private abbrev V := regularAlgebras p

private def degreeOne : formPresheaf (V p) 1 ≅ omegaPresheaf p :=
  NatIso.ofComponents (fun U => (ε ((V p).obj U)).toModuleIso) (by
    intro U W i
    apply ModuleCat.hom_ext
    exact LinearMap.ext (one_natural ((V p).map i).hom))

private abbrev J := Opens.grothendieckTopology (TopCat.of X)
private abbrev η (U : Opens X) := (toSheafify (J (X:=X)) (formPresheaf (V p) 1)).app (op U)

theorem exterior_representative (U : Opens X)
    (a b : (V p).obj (op U)) (w : (omegaSheaf p).obj.obj (op ⊤))
    (h : (omegaSheaf p).obj.map (homOfLE (show U ≤ ⊤ from le_top)).op w =
      regularize p U (a • D K _ b)) :
    ∃ v : ((sheafDeRhamComplex p).X 1).obj.obj (op ⊤),
      ((sheafDeRhamComplex p).X 1).obj.map (homOfLE (show U ≤ ⊤ from le_top)).op v =
        η p U (a • exactWedge K (fun _ : Fin 1 => b)) := by
  let i := (homOfLE (show U ≤ ⊤ from le_top)).op
  let e := (presheafToSheaf (J (X:=X)) (ModuleCat.{u} K)).mapIso (degreeOne p)
  let t := a • exactWedge K (fun _ : Fin 1 => b)
  have he : (degreeOne p).hom.app (op U) t = a • D K _ b := by
    let B := (V p).obj (op U)
    change exteriorPower.oneEquiv B Ω[B⁄K] (a • exactWedge K (fun _ : Fin 1 => b)) = a • D K B b
    rw [exactWedge,map_smul,exteriorPower.oneEquiv_ιMulti]
  have hr : e.hom.hom.app (op U) (η p U t) = regularize p U (a • D K _ b) :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app
      (toSheafify_naturality (J (X:=X)) (degreeOne p).hom).symm (op U))) t).trans
        (congrArg (regularize p U) he)
  refine ⟨e.inv.hom.app (op ⊤) w, ?_⟩
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e.inv.hom.naturality i).symm) w).trans ?_
  change e.inv.hom.app (op U) ((omegaSheaf p).obj.map i w) = _
  erw [h,← hr]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (congrArg (fun f => f.hom.app (op U)) e.hom_inv_id)) (η p U t)

end
end BinomialPowerSums.MiddleDescent
