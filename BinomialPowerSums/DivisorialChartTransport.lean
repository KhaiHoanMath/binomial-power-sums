import BinomialPowerSums.CartierCrossingQuasiIso
import BinomialPowerSums.DivisorialChartComplex
import BinomialPowerSums.DivisorialAffineSquare

/-! # Transport of the canonical logarithmic comparison
The two vertical maps are induced by the coordinate isomorphism of the
punctured affine schemes. Naturality of the universal exterior differential
makes them morphisms of complexes, including in degree zero. -/
namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite LogBoundary UniversalExterior KaehlerDifferential
open scoped ExteriorAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {K A S J : Type u} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]
  [Algebra A S] [IsScalarTower K A S]
variable {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (U : X.Opens) (V : (Opens X)ᵒᵖ)

set_option maxHeartbeats 1200000 in
/-- The logarithmic map on the two rings of functions of a basis open
inherits the comparison from an isomorphic affine model of the restriction. -/
theorem localLog_quasiIso_of_square {f : A →ₐ[K] S} (E : ChartSquare f (toPuncturedRing p U V))
    (v : J → Sˣ) (w : ℕ)
    (hd : ∀ n (a : ⋀[S]^n Ω[S⁄K]), a ∈ weight (A:=A) v n w →
      deRhamDifferential (A:=K) n a ∈ weight (A:=A) v (n+1) w)
    (hW : ∀ n, weightSpace (K:=K) (A:=A) v n w = ringWeight f n n)
    (hQ : QuasiIso (CartierCrossing.latticeInclusion v w hd)) :
    QuasiIso (localLogInclusion p U V) := by
  let T := (SchemeForms.regularAlgebras p).obj (puncturedOpen U V)
  let L (n) : ModuleCat.of K (weightSpace (K:=K) (A:=A) v n w) ≅
      ModuleCat.of K (ringWeight (toPuncturedRing p U V) n n) :=
    ((E.forms n).ofSubmodules _ _ (by rw [hW n]; exact E.map_weight n n)).toModuleIso
  let M (n) : ModuleCat.of K (⋀[S]^n Ω[S⁄K]) ≅ ModuleCat.of K (⋀[T]^n Ω[T⁄K]) := (E.forms n).toModuleIso
  let e : CartierCrossing.latticeComplex v w hd ≅ localLogComplex p U V :=
    HomologicalComplex.Hom.isoOfComponents L (by
      rintro n j rfl
      simp only [CartierCrossing.latticeComplex,localLogComplex,CochainComplex.of_d]
      exact ModuleCat.hom_ext (LinearMap.ext (fun a => Subtype.ext
        ((LinearMap.congr_fun (pullForm_d E.onOpen.toAlgHom n) a.1).symm))))
  let g : CartierCrossing.punctureComplex K S ≅ localPuncturedComplex p U V :=
    HomologicalComplex.Hom.isoOfComponents M (by
      rintro n j rfl
      simp only [CartierCrossing.punctureComplex,localPuncturedComplex,CochainComplex.of_d]
      exact ModuleCat.hom_ext (LinearMap.ext (fun a => (LinearMap.congr_fun (pullForm_d E.onOpen.toAlgHom n) a).symm)))
  refine (quasiIso_iff_of_arrow_mk_iso (CartierCrossing.latticeInclusion v w hd) (localLogInclusion p U V) ?_).mp hQ
  refine Arrow.isoMk e g ?_
  apply HomologicalComplex.hom_ext
  intro n
  exact ModuleCat.hom_ext (LinearMap.ext (fun _ => rfl))

end
end BinomialPowerSums.DivisorialLog
