import BinomialPowerSums.UniversalDeRhamSheaf
import BinomialPowerSums.DixonHigherForms

/-! # The canonical de Rham complex in relative dimension one

The zeroth and first exterior powers identify with the ring and its Kähler
module, compatibly with the universal exterior differential. If the sheaves
of higher exterior powers vanish, these identifications extend in all degrees
to the two-term sheaf complex of regular functions and regular one-forms.
-/
namespace BinomialPowerSums.UniversalExterior
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace KaehlerDifferential
open ProductLogResidue.SplitLaurent SchemeForms
open scoped ExteriorAlgebra ZeroObject
noncomputable section
universe u
variable {K A B : Type u} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem pull_scaled_wedge (f : A →ₐ[K] B) (n : ℕ) (a : A) (v : Fin n → A) :
    pullForm f n (a • exteriorPower.ιMulti A n (fun i => D K A (v i))) =
      f a • exteriorPower.ιMulti B n (fun i => D K B (f (v i))) := by
  let := f.toAlgebra
  let := IsScalarTower.of_algebraMap_eq' (R:=K) (S:=A) (A:=B) f.comp_algebraMap.symm
  change exteriorPullback K A B n (a • _) = _
  rw [map_smul,exteriorPullback_wedge]
  simp only [map_D]
  rfl

private abbrev ε₀ (A : Type u) [CommRing A] [Algebra K A] :=
  (exteriorPower.zeroEquiv A Ω[A⁄K]).restrictScalars K
private abbrev ε₁ (A : Type u) [CommRing A] [Algebra K A] :=
  (exteriorPower.oneEquiv A Ω[A⁄K]).restrictScalars K

private theorem zero_natural (f : A →ₐ[K] B) (w : ⋀[A]^0 Ω[A⁄K]) :
    ε₀ B (pullForm f 0 w) = f (ε₀ A w) := by
  have h := ext_on_exact_generators (K:=K)
    ((ε₀ B).toLinearMap.comp (pullForm f 0)).toAddMonoidHom
    (f.toLinearMap.comp (ε₀ A).toLinearMap).toAddMonoidHom (fun a v => by
      change exteriorPower.zeroEquiv B _ (pullForm f 0 _) = f (exteriorPower.zeroEquiv A _ _)
      rw [pull_scaled_wedge,map_smul,map_smul,exteriorPower.zeroEquiv_ιMulti,exteriorPower.zeroEquiv_ιMulti]
      simp)
  exact DFunLike.congr_fun h w

private theorem one_natural (f : A →ₐ[K] B) (w : ⋀[A]^1 Ω[A⁄K]) :
    ε₁ B (pullForm f 1 w) = pullOne f (ε₁ A w) := by
  have h := ext_on_exact_generators (K:=K)
    ((ε₁ B).toLinearMap.comp (pullForm f 1)).toAddMonoidHom
    ((pullOne f).comp (ε₁ A).toLinearMap).toAddMonoidHom (fun a v => by
      change exteriorPower.oneEquiv B _ (pullForm f 1 _) = pullOne f (exteriorPower.oneEquiv A _ _)
      rw [pull_scaled_wedge,map_smul,map_smul,exteriorPower.oneEquiv_ιMulti,exteriorPower.oneEquiv_ιMulti,
        pullOne_smul,pullOne_D])
  exact DFunLike.congr_fun h w

private theorem zero_d (w : ⋀[A]^0 Ω[A⁄K]) :
    D K A (ε₀ A w) = ε₁ A (deRhamDifferential (A:=K) 0 w) := by
  have h := ext_on_exact_generators (K:=K)
    ((D K A).toLinearMap.comp (ε₀ A).toLinearMap).toAddMonoidHom
    ((ε₁ A).toLinearMap.comp (deRhamDifferential (A:=K) 0)).toAddMonoidHom (fun a v => by
      let b : Fin 1 → A := fun _ => a
      have e : (fun i => D K A (v i)) = (fun i : Fin 0 => D K A (b i.succ)) := funext (fun i => Fin.elim0 i)
      change D K A (exteriorPower.zeroEquiv A _ (a • _)) = exteriorPower.oneEquiv A _ (deRhamDifferential (A:=K) 0 _)
      rw [map_smul,exteriorPower.zeroEquiv_ιMulti,smul_eq_mul,mul_one,e,show a = b 0 from rfl,
        deRhamDifferential_smul_ιMulti_D,exteriorPower.oneEquiv_ιMulti])
  exact DFunLike.congr_fun h w

variable {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K))
private abbrev V := regularAlgebras p

private def degreeZero : formPresheaf (V p) 0 ≅ functionsPresheaf p :=
  NatIso.ofComponents (fun U => (ε₀ ((V p).obj U)).toModuleIso) (by
    intro U W i
    apply ModuleCat.hom_ext
    exact LinearMap.ext (zero_natural ((V p).map i).hom))

private def degreeOne : formPresheaf (V p) 1 ≅ omegaPresheaf p :=
  NatIso.ofComponents (fun U => (ε₁ ((V p).obj U)).toModuleIso) (by
    intro U W i
    apply ModuleCat.hom_ext
    exact LinearMap.ext (one_natural ((V p).map i).hom))

private theorem degree_d :
    (degreeZero p).hom ≫ presheafD p = presheafDifferential (V p) 0 ≫ (degreeOne p).hom := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  exact LinearMap.ext zero_d

private abbrev Sh := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} K)

variable (h : ∀ n, 2≤n → IsZero (formSheaf (V p) n))

private def degreeIso : ∀ n, (sheafDeRhamComplex p).X n ≅ (curveComplex p).X n
  | 0 => (Sh (K:=K) (X:=X)).mapIso (degreeZero p)
  | 1 => (Sh (K:=K) (X:=X)).mapIso (degreeOne p)
  | q+2 => (h (q+2) (by omega)).isoZero

/-- The universal exterior de Rham complex agrees canonically with O → Ω¹
whenever its higher exterior sheaves vanish. -/
def curveComplexIso : sheafDeRhamComplex p ≅ curveComplex p :=
  HomologicalComplex.Hom.isoOfComponents (degreeIso p h) (by
    intro i j hij
    obtain rfl : i+1=j := hij
    cases i with
    | zero =>
      change (Sh (K:=K) (X:=X)).map (degreeZero p).hom ≫ (curveComplex p).d 0 1 =
        (sheafDeRhamComplex p).d 0 1 ≫ (Sh (K:=K) (X:=X)).map (degreeOne p).hom
      have d : (curveComplex p).d 0 1 = sheafD p :=
        CochainComplex.of_d (curveTerm p) (curveDifferential p) 0
      rw [fromAlgebraPresheaf_d,d]
      change (Sh (K:=K) (X:=X)).map (degreeZero p).hom ≫
        (Sh (K:=K) (X:=X)).map (presheafD p) =
        (Sh (K:=K) (X:=X)).map (presheafDifferential (V p) 0) ≫
        (Sh (K:=K) (X:=X)).map (degreeOne p).hom
      rw [← Functor.map_comp,← Functor.map_comp,degree_d]
    | succ i => exact (Limits.isZero_zero _).eq_of_tgt _ _)

end
end BinomialPowerSums.UniversalExterior

namespace BinomialPowerSums.DixonElliptic.ProjectiveModel
open AlgebraicGeometry CategoryTheory UniversalExterior
noncomputable section
variable {k : Type} [Field k] (t : k)

/-- The two-term de Rham complex used for the proper Dixon class computes the
standard sheafified full de Rham complex on this very same scheme. -/
def canonicalCurveComplexIso (hΔ : t^3*(1-27*t)≠0) :
    sheafDeRhamComplex (toBase t) ≅ SchemeForms.curveComplex (toBase t) :=
  curveComplexIso _ (higherSheaf_isZero t hΔ)
end
end BinomialPowerSums.DixonElliptic.ProjectiveModel
