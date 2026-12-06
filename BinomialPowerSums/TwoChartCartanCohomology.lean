import BinomialPowerSums.TwoChartCartanConnection
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! # The first cohomology of the two-chart Cartan complex

The kernel modulo the boundaries in the two-chart model is canonically
the categorical homology of its actual short complex. This identification
can be applied to any cochain model equipped with the three coordinate
isomorphisms and the two overlapping differential formulas.
-/
namespace BinomialPowerSums.TwoChartCartan
open CategoryTheory Limits PeriodSubquotient KaehlerDifferential
open scoped KaehlerDifferential
noncomputable section
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable (l r : A →ₐ[K] B)

def cartanShortComplex : ShortComplex (ModuleCat K) :=
  ShortComplex.moduleCatMk (boundary l r) (coboundary l r)
    (LinearMap.ext fun x => coboundary_boundary l r x)

/-- Categorical homology of the two-chart differential is the explicit
quotient of cocycles by coboundaries. -/
def cartanHomologyIso : (cartanShortComplex l r).homology ≅ ModuleCat.of K (H₁ l r) := by
  let S := cartanShortComplex l r
  let e := S.moduleCatLeftHomologyData.homologyIso
  have h : LinearMap.range S.moduleCatToCycles = boundariesInCycles (boundary l r) (coboundary l r) := by
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a,rfl⟩
    · rintro ⟨a,ha⟩
      exact ⟨a,Subtype.ext ha⟩
  exact e ≪≫ (Submodule.quotEquivOfEq _ _ h).toModuleIso

/-- An explicit coordinate calculation in degrees zero through two identifies
the first cohomology of a cochain complex with the Cartan quotient. -/
def cohomologyIsoOfCoordinates (C : CochainComplex (ModuleCat K) ℤ)
    (e₀ : C.X 0 ≅ ModuleCat.of K (A × A))
    (e₁ : C.X 1 ≅ ModuleCat.of K (C₁ K A B))
    (e₂ : C.X 2 ≅ ModuleCat.of K Ω[B⁄K])
    (h₀ : e₀.hom ≫ ModuleCat.ofHom (boundary l r) = C.d 0 1 ≫ e₁.hom)
    (h₁ : e₁.hom ≫ ModuleCat.ofHom (coboundary l r) = C.d 1 2 ≫ e₂.hom) :
    C.homology 1 ≅ ModuleCat.of K (H₁ l r) := by
  let e : C.sc' 0 1 2 ≅ cartanShortComplex l r := ShortComplex.isoMk e₀ e₁ e₂ h₀ h₁
  exact C.homologyIsoSc' 0 1 2 (by decide) (by decide) ≪≫
    (ShortComplex.homologyFunctor (ModuleCat K)).mapIso e ≪≫ cartanHomologyIso l r

end
end BinomialPowerSums.TwoChartCartan
