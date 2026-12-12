import BinomialPowerSums.CrossingResidueComplex
import BinomialPowerSums.DivisorialChartComparison

/-! # The crossing hypotheses on the rings of an adapted affine open

The normal equations of an adapted chart give the transversality and
injectivity used for residue. The punctured ring is the section ring
on the intersection with the original open. -/

namespace BinomialPowerSums.DivisorialLog.Adapted
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite KaehlerDifferential
open ProductLogResidue.SplitLaurent LogBoundary CrossingResidue UniversalExterior CartierCrossing
open scoped ExteriorAlgebra Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
variable {p : X ⟶ Spec (.of K)} {U V : Opens X} (C : Adapted p U V)
private abbrev A (p : X ⟶ Spec (.of K)) (V : Opens X) := (SchemeForms.regularAlgebras p).obj (op V)
private abbrev S (p : X ⟶ Spec (.of K)) (U V : Opens X) :=
  (SchemeForms.regularAlgebras p).obj (puncturedOpen U (op V))
local notation "A₀" => A p V
local notation "L" => S p U V
local notation "ρ" => toPuncturedRing p U (op V)
local notation "t" => chartFactor C.normal C.equation

/-- A choice of the ordinary Kähler coframe from the formally étale coordinates. -/
def coframe : Module.Basis (Fin C.dim) A₀ Ω[A₀⁄K] := C.exactCoframe.choose

theorem coframe_apply (i : Fin C.dim) : C.coframe i = D K A₀ (C.coords i) :=
  C.exactCoframe.choose_spec i

theorem coframe_normal (i : C.I) : C.coframe (C.normal i) = D K A₀ (C.equation i) :=
  C.coframe_apply _

theorem coframe_commutes : ∀ i j, Function.Commute (frameDerivative C.coframe i)
    (frameDerivative C.coframe j) :=
  CartierFrameResidue.exactFrame_commutes C.coframe C.coords C.coframe_apply

/-- Relative flatness of the chart gives cancellation of every
remaining parameter on the intersections. -/
theorem chart_transverse (w q : ℕ) (s : Fin (w+1+q) ↪o Fin C.dim) :
    transverse (fun j => t (s j)) Finset.univ (w+1) := by
  let := (MvPolynomial.aeval (R:=K) C.coords).toRingHom.toAlgebra
  have : Module.Flat (MvPolynomial (Fin C.dim) K) A₀ := C.etale.2
  have he : (fun j => algebraMap (MvPolynomial (Fin C.dim) K) A₀ (MvPolynomial.X (C.normal j))) =
      C.equation := funext fun j => MvPolynomial.aeval_X C.coords (C.normal j)
  rw [← he]
  exact transverse_chartFactor (k:=K) C.normal s Finset.univ (w+1)

private instance punctureAlgebra : Algebra A₀ L := (ρ).toRingHom.toAlgebra
private instance punctureTower : IsScalarTower K A₀ L :=
  IsScalarTower.of_algebraMap_eq fun k => ((ρ).commutes k).symm

theorem puncture_localization : IsLocalization.Away (∏ i, C.equation i) L := by
  have he : (puncturedOpen U (op V)).unop = X.basicOpen (∏ i, C.equation i) :=
    (Opens.functor_map_eq_inf U V).trans C.cut
  have hle : (puncturedOpen U (op V)).unop ≤ V :=
    (Opens.functor_map_eq_inf U V).le.trans inf_le_left
  exact C.affine.isLocalization_of_eq_basicOpen (∏ i, C.equation i) (homOfLE hle) he

include C in
theorem puncture_injective : Function.Injective (algebraMap A₀ L) := by
  let := (MvPolynomial.aeval (R:=K) C.coords).toRingHom.toAlgebra
  have : Module.Flat (MvPolynomial (Fin C.dim) K) A₀ := C.etale.2
  have : IsLocalization.Away
      (∏ i, algebraMap (MvPolynomial (Fin C.dim) K) A₀ (MvPolynomial.X (C.normal i))) L := by
    have he (i) : algebraMap (MvPolynomial (Fin C.dim) K) A₀ (MvPolynomial.X (C.normal i)) =
        C.equation i := MvPolynomial.aeval_X C.coords (C.normal i)
    simp only [he]
    exact C.puncture_localization
  exact injective_chart_localization (k:=K) C.normal L

/-- The equations as units in the actual punctured ring. -/
def boundaryUnit : C.I → Lˣ :=
  let := C.puncture_localization
  equationUnit C.equation

theorem boundaryUnit_eq (i : C.I) :
    algebraMap A₀ L (C.equation i) = (C.boundaryUnit i : L) := by
  let := C.puncture_localization
  exact (equation_isUnit (S:=L) C.equation i).unit_spec.symm

theorem weight_eq (n w : ℕ) :
    ringWeight ρ n w = weightSpace (K:=K) (A:=A₀) C.boundaryUnit n w := by
  let := C.puncture_localization
  exact congrArg (Submodule.restrictScalars K)
    (divisorialWeight_eq_primeEquations_of_regular_prime_or_unit (K:=K) (S:=L)
      C.equation C.prime C.regular n w)

/-- Poincaré residue on the actual weighted modules of the punctured ring. -/
def ringResidueIso (w : ℕ) :
    universalGradeComplex (K:=K) (A:=A₀) C.boundaryUnit w ≅
      iteratedDelay (faceComplex K t (components C.normal) (w+1)) (w+1) :=
  let := C.puncture_localization
  residueComplexIso (∏ i, C.equation i) C.normal C.coframe C.equation C.boundaryUnit
    C.boundaryUnit_eq C.coframe_normal C.coframe_commutes C.puncture_injective w (C.chart_transverse w)

end
end BinomialPowerSums.DivisorialLog.Adapted
