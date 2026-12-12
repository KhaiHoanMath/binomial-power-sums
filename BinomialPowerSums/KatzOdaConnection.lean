import BinomialPowerSums.KatzOdaHyperScalars
import BinomialPowerSums.KatzOdaLeibniz
import BinomialPowerSums.RelativeGeometricFiltration

/-! # The Gauss–Manin connection from Katz–Oda

For any smooth scheme over ℚ(z), the connecting morphism of the
absolute–relative exact sequence defines a connection on the actual
ℚ(z)-vector space of de Rham hypercohomology. Its Leibniz rule follows
from the scalar defect and the comparison for restriction of scalars.
-/

namespace BinomialPowerSums.ParameterCotangent
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace UniversalExterior
open RelativePeriodAlgebra PeriodSubquotient VectorSheafScalars DivisorialLog
open scoped Differential
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] HasDerivedCategory.standard rationalParameter

private abbrev res := ModuleCat.restrictScalars.{0} (algebraMap ℚ K)

section Transport
variable {M : ModuleCat.{0} K} {N : ModuleCat.{0} ℚ}
  (e : res.obj M ≅ N) (d : N ⟶ N) (s : K → (N ⟶ N))
  (hs : ∀ a, res.map (a • 𝟙 M) ≫ e.hom = e.hom ≫ s a)
  (hd : ∀ a, s a ≫ d = d ≫ s a + s a′)

include hs hd in
private theorem transport_leibniz (a : K) :
    res.map (a • 𝟙 M) ≫ (e.hom ≫ d ≫ e.inv) =
      res.map (a′ • 𝟙 M) + (e.hom ≫ d ≫ e.inv) ≫ res.map (a • 𝟙 M) := by
  apply (cancel_mono e.hom).mp
  simp only [Preadditive.add_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id, hs]
  rw [← Category.assoc, hs, Category.assoc, hd, Preadditive.comp_add,
    Iso.inv_hom_id_assoc, add_comm]

include hs hd in
/-- Transport an operator across a scalar comparison preserving the
action of the rational function field. -/
def connectionOfScalarComparison : Connection K M where
  deriv := (e.hom ≫ d ≫ e.inv).hom.toAddMonoidHom
  leibniz a x :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (transport_leibniz e d s hs hd a)) x

end Transport

section Presheaf
variable {T : TopCat.{0}} {V W : (Opens T)ᵒᵖ ⥤ CommAlgCat.{0} K}
    (hV : (katzOdaSequence V).ShortExact) (hW : (katzOdaSequence W).ShortExact)

/-- The connection whenever the Katz–Oda sequence on a space is exact. -/
def katzOdaConnectionOfExact (q : ℤ) :
    Connection K (hypercohomology (fromAlgebraPresheaf V) q) :=
  connectionOfScalarComparison (relativeHyperIso V q) (katzOdaBoundaryOfExact hV q)
    (fun a => scalarOnCohomology V a q) (relativeHyperIso_scalar V q)
    (fun a => katzOdaBoundaryOfExact_leibniz V hV a q)

/-- A map on relative forms lifting to a morphism of exact sequences
commutes with the resulting connections. -/
theorem katzOdaConnectionOfExact_horizontal (φ : katzOdaSequence V ⟶ katzOdaSequence W)
    (hφ : ∀ n, φ.τ₁.f (n+1) = φ.τ₃.f n) (q : ℤ)
    (f : hypercohomology (fromAlgebraPresheaf V) q ⟶ hypercohomology (fromAlgebraPresheaf W) q)
    (hf : res.map f ≫ (relativeHyperIso W q).hom =
      (relativeHyperIso V q).hom ≫ (hyperFunctor ℚ T q).map φ.τ₃) :
    (katzOdaConnectionOfExact hV q).Horizontal (katzOdaConnectionOfExact hW q) f.hom := by
  have hn : katzOdaBoundaryOfExact hV q ≫ (hyperFunctor ℚ T q).map φ.τ₃ =
      (hyperFunctor ℚ T q).map φ.τ₃ ≫ katzOdaBoundaryOfExact hW q :=
    katzOdaBoundaryOfExact_naturality hV hW φ hφ q
  have hc : ((relativeHyperIso V q).hom ≫ katzOdaBoundaryOfExact hV q ≫
        (relativeHyperIso V q).inv) ≫ res.map f = res.map f ≫
        (relativeHyperIso W q).hom ≫ katzOdaBoundaryOfExact hW q ≫
          (relativeHyperIso W q).inv := by
    apply (cancel_mono (relativeHyperIso W q).hom).mp
    simp only [Category.assoc, hf, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id, hn]
    rw [← Category.assoc (res.map f), hf, Category.assoc]
  exact fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hc) x
end Presheaf

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [Smooth p] (q : ℤ)

/-- Gauss–Manin differentiation with respect to z on the de Rham
hypercohomology of a smooth scheme over ℚ(z). -/
def gaussManinConnection : Connection K (hypercohomology (sheafDeRhamComplex p) q) :=
  katzOdaConnectionOfExact (katzOdaSequence_shortExact p) q

/-- Explicit computation of the derivative by the connecting map. -/
theorem gaussManinConnection_apply (x : hypercohomology (sheafDeRhamComplex p) q) :
    (gaussManinConnection p q).deriv x =
      (relativeHyperIso (SchemeForms.regularAlgebras p) q).inv
        (katzOdaBoundary p q ((relativeHyperIso (SchemeForms.regularAlgebras p) q).hom x)) := rfl

/-- Compatibility with the expression of the boundary on relative forms
whose scalars are restricted after sheafification. -/
theorem gaussManinConnection_restricted (x : hypercohomology (sheafDeRhamComplex p) q) :
    (restrictHyperIso ℚ K (TopCat.of X) q (sheafDeRhamComplex p)).hom
        ((gaussManinConnection p q).deriv x) =
      restrictedKatzOdaBoundary p q
        ((restrictHyperIso ℚ K (TopCat.of X) q (sheafDeRhamComplex p)).hom x) := by
  let e := restrictHyperIso ℚ K (TopCat.of X) q (sheafDeRhamComplex p)
  let f := relativeOverBaseIso (k := ℚ) (SchemeForms.regularAlgebras p)
  let H := hyperFunctor ℚ (TopCat.of X) q
  have hf : hypercohomologyIso f.hom q = H.mapIso f := Iso.ext rfl
  unfold restrictedKatzOdaBoundary
  erw [hf]
  change ((e.hom ≫ H.map f.inv ≫ katzOdaBoundary p q ≫ H.map f.hom ≫ e.inv) ≫ e.hom) x =
    (e.hom ≫ H.map f.inv ≫ katzOdaBoundary p q ≫ H.map f.hom) x
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rfl

end
end BinomialPowerSums.ParameterCotangent
