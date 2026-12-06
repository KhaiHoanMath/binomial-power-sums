import BinomialPowerSums.DivisorialLogSheaf
import BinomialPowerSums.DivisorialLogEquations
import Mathlib.AlgebraicGeometry.AffineScheme

/-! # Finite equations for the global logarithmic generators on an affine open

Let V be an affine chart in an arbitrary scheme over a field. If the open
complement cuts V along the nonvanishing locus of a product of regular prime
equations, its intrinsic logarithmic generators are exactly the sheafification
images of the weighted exterior forms in those equations.
-/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open KaehlerDifferential LogBoundary UniversalExterior
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (U V : Opens X)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
private abbrev cut := U.isOpenEmbedding.functor.obj ((Opens.map U.inclusion').obj V)
private theorem cutLe : cut U V ≤ V := (Opens.functor_map_eq_inf U V).le.trans inf_le_left
private abbrev ringAt (W : Opens X) := (SchemeForms.regularAlgebras p).obj (op W)
private abbrev ρ : ringAt p V →ₐ[K] ringAt p (cut U V) :=
  ((SchemeForms.regularAlgebras p).map (homOfLE (cutLe U V)).op).hom
private instance chartAlgebra : Algebra (ringAt p V) (ringAt p (cut U V)) := (ρ p U V).toRingHom.toAlgebra
private instance chartScalarTower : IsScalarTower K (ringAt p V) (ringAt p (cut U V)) :=
  IsScalarTower.of_algebraMap_eq fun k ↦ ((ρ p U V).commutes k).symm

variable {I : Type u} [Fintype I] (t : I → ringAt p V)
  (hV : IsAffineOpen V) (hcut : V ⊓ U = X.basicOpen (∏ i, t i))

include hV hcut in
private theorem cutLocalization :
    IsLocalization.Away (∏ i, t i) (ringAt p (cut U V)) :=
  hV.isLocalization_of_eq_basicOpen (∏ i, t i) (homOfLE (cutLe U V))
    ((Opens.functor_map_eq_inf U V).trans hcut)

include t hV hcut in
/-- The finite equation weight inside the exterior Kähler forms of the actual
ring of sections on V ∩ U. -/
def finiteChartWeight (n w : ℕ) : Submodule K (⋀[ringAt p (cut U V)]^n Ω[ringAt p (cut U V)⁄K]) := by
  haveI := cutLocalization p U V t hV hcut
  exact (weight (K := K) (A := ringAt p V) (equationUnit (S := ringAt p (cut U V)) t) n w).restrictScalars K

theorem ringWeight_eq_finiteChart (ht : ∀ i, Prime (t i) ∨ IsUnit (t i))
    (hr : ∀ i, IsLeftRegular (t i)) (n w : ℕ) :
    ringWeight (ρ p U V) n w = finiteChartWeight p U V t hV hcut n w := by
  have := cutLocalization p U V t hV hcut
  exact congrArg (fun m : Submodule (ringAt p V) (⋀[ringAt p (cut U V)]^n Ω[ringAt p (cut U V)⁄K]) ↦
    m.restrictScalars K) (divisorialWeight_eq_primeEquations_of_regular_prime_or_unit t ht hr n w)

/-- A section is one of the global weight generators on V precisely when it
is the sheafification image of a wedge in the finite equation weight. -/
theorem mem_generators_affine_equations (ht : ∀ i, Prime (t i) ∨ IsUnit (t i))
    (hr : ∀ i, IsLeftRegular (t i)) (w n : ℕ) (x : (onComplement p U n).obj (op V)) :
    x ∈ generators p U w n (op V) ↔ ∃ a, a ∈ finiteChartWeight p U V t hV hcut n w ∧
      ((toSheafify (Opens.grothendieckTopology (TopCat.of X)) (formPresheaf (SchemeForms.regularAlgebras p) n)).app (op (cut U V))) a = x := by
  rw [← ringWeight_eq_finiteChart p U V t hV hcut ht hr n w]
  rfl

end
end BinomialPowerSums.DivisorialLog
