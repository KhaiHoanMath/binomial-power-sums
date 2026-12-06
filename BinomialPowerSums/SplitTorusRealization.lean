import BinomialPowerSums.IteratedLogComparison
import BinomialPowerSums.SplitLaurentExterior
import BinomialPowerSums.RelativeCoordinateComplex
import Mathlib.Algebra.Module.PUnit

/-! # Split logarithmic charts over the affine torus–cube

The ordinary exterior complex and its subcomplex of forms vanishing on the
cubical faces supply horizontal coefficient complexes on the polar open.
On their products with normal tori, logarithmic comparison applies in every
degree. For the absolute complex we also identify the graded modules on
the punctured chart with the Kähler exterior powers of its coordinate ring.

The products here are formed by adjoining normal coordinates to the given
affine open. To apply this calculation along the boundary of a proper
compactification, one still needs logarithmic comparison on its actual
étale coordinate charts and descent through their overlaps. The polar open
itself supplies the coefficients in these product constructions.
-/

namespace BinomialPowerSums.ProductLogResidue.Iterated

open PeriodSubquotient RelativeTopDeRham RelativePeriodAlgebra
open scoped ExteriorAlgebra Differential
open KaehlerDifferential
noncomputable section
universe u v

variable {K : Type u} [Field K] [Differential K]

/-- Extend a nonnegatively graded module by zero in the negative degrees. -/
def extendGrading (M : ℕ → ModuleCat.{v} K) : ℤ → ModuleCat.{v} K
  | .ofNat j => M j
  | .negSucc _ => ModuleCat.of K PUnit.{v+1}

private def extendD (M : ℕ → ModuleCat.{v} K) (d : ∀ j, M j →ₗ[K] M (j+1)) :
    (j : ℤ) → extendGrading M j →ₗ[K] extendGrading M (j+1)
  | .ofNat j => d j
  | .negSucc _ => 0

private def extendConnection (M : ℕ → ModuleCat.{v} K) (D : ∀ j, Connection K (M j)) :
    (j : ℤ) → Connection K (extendGrading M j)
  | .ofNat j => D j
  | .negSucc _ => { deriv := 0, leibniz := fun _ _ => @Subsingleton.elim PUnit.{v+1} _ _ _ }

/-- The extension by zero of a nonnegative horizontal cochain complex. -/
def CoeffComplex.ofNonnegative (M : ℕ → ModuleCat.{v} K) (d : ∀ j, M j →ₗ[K] M (j+1))
    (D : ∀ j, Connection K (M j)) (dd : ∀ j x, d (j+1) (d j x) = 0)
    (hd : ∀ j, (D j).Horizontal (D (j+1)) (d j)) : CoeffComplex.{u,v} K where
  X := extendGrading M
  d := extendD M d
  sq j x := by
    cases j with
    | ofNat j => exact dd j x
    | negSucc j => exact map_zero _
  nabla := extendConnection M D
  hd j x := by
    cases j with
    | ofNat j => exact hd j x
    | negSucc j => exact (map_zero _).symm

section Realization

variable (K) (A : Type v) [CommRing A] [Algebra K A]
variable {d : ℕ} (b : Module.Basis (Fin d) A Ω[A⁄K])

/-- Genuine Kähler exterior powers on the finite Laurent product,
extended by zero in negative degrees. -/
def exteriorGrading (m : ℕ) (j : ℤ) : ModuleCat.{v} K :=
  extendGrading (fun k => ModuleCat.of K
    (⋀[SplitLaurent.torusAlgebra K A m]^k Ω[SplitLaurent.torusAlgebra K A m⁄K])) j

private def splitExteriorStep (m : ℕ) : (j : ℤ) → exteriorGrading K A (m+1) (j+1) ≃ₗ[K]
    (ℤ →₀ exteriorGrading K A m (j+1)) × (ℤ →₀ exteriorGrading K A m j)
  | .ofNat j => (SplitLaurent.exteriorCoefficients K (SplitLaurent.torusAlgebra K A m)
      (SplitLaurent.torusFrame K A b m) j).restrictScalars K
  | .negSucc 0 => (SplitLaurent.zeroFormCoefficients K (SplitLaurent.torusAlgebra K A m)).trans
      (LinearEquiv.prodUnique (M₂ := ℤ →₀ PUnit.{v+1})).symm
  | .negSucc (_+1) => LinearEquiv.ofSubsingleton PUnit.{v+1} ((ℤ →₀ PUnit.{v+1}) × (ℤ →₀ PUnit.{v+1}))

private def regrade (m : ℕ) {i j : ℤ} (e : i = j) :
    exteriorGrading K A m i ≃ₗ[K] exteriorGrading K A m j := by
  subst j
  exact LinearEquiv.refl _ _

/-- A coefficient complex expressed in the true Kähler exterior powers in
all degrees induces the same identification on every iterated punctured
chart. Its chart index j represents total degree j+m. -/
def torusChartExteriorEquiv (b : Module.Basis (Fin d) A Ω[A⁄K]) (C : CoeffComplex.{u,v} K)
    (E : ∀ j, C.X j ≃ₗ[K] exteriorGrading K A 0 j) :
    (m : ℕ) → (j : ℤ) → (C.torusChart m).X j ≃ₗ[K] exteriorGrading K A m (j+m)
  | 0, j => (E j).trans (regrade K A 0 (by omega))
  | m+1, j => by
    have es := (Finsupp.mapRange.linearEquiv (α := ℤ) (torusChartExteriorEquiv b C E m (j+1))).prodCongr
      (Finsupp.mapRange.linearEquiv (α := ℤ) (torusChartExteriorEquiv b C E m j))
    rw [show (j+1)+(m:ℤ) = (j+m)+1 by omega] at es
    exact es.trans ((splitExteriorStep K A b m (j+m)).symm.trans (regrade K A (m+1) (by omega)))

end Realization

section PolarOpen

attribute [local instance 2000] Ring.toIntAlgebra
variable {t c : ℕ} (B : MvPolynomial (Index t c) K)

/-- Horizontal coefficient complex on the affine polar open relative to the
union of its cubical faces. -/
def polarRelativeComplex : CoeffComplex K :=
  CoeffComplex.ofNonnegative (fun k => ModuleCat.of K (AffineRelativeForms B k)) (affineRelativeD B)
    (relativeDegreeConnection B) (fun _ => affineRelativeD_squared B) (fun _ w => (affineRelativeD_horizontal B w).symm)

/-- Relative comparison on products of the polar open with coordinate
hyperplanes. Its restriction is horizontal in the original parameter. -/
def polarRelativeLogComparison [CharZero K] (m : ℕ) (q : ℤ) :=
  logTorusCohomologyEquiv (polarRelativeComplex B) m q

theorem polarRelativeLogComparison_horizontal [CharZero K] (m : ℕ) (q : ℤ) :
    (((polarRelativeComplex B).logChart m).cohomConnection (q-m-1)).Horizontal
      (((polarRelativeComplex B).torusChart m).cohomConnection (q-m-1))
      (polarRelativeLogComparison B m q).toLinearMap :=
  logTorusCohomologyEquiv_horizontal (polarRelativeComplex B) m q

/-- Differentiate each coefficient while fixing all spatial coordinates. -/
private def coordinateConnection (k : ℕ) : Connection K (CoordinateForm (t+c) k (OpenRing B)) where
  deriv :=
    { toFun := fun a s => parameterDerivative (polarPolynomial B) (a s)
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
  leibniz a w := by
    funext s
    change parameterDerivative (polarPolynomial B) (a • w s) = a′ • w s + a • parameterDerivative _ (w s)
    simp only [Algebra.smul_def, Derivation.leibniz, parameter_algebraMap, Algebra.algebraMap_self_apply]
    ring

private theorem affineD_horizontal (k : ℕ) :
    (coordinateConnection B k).Horizontal (coordinateConnection B (k+1)) (affineD B k) := by
  intro w
  funext s
  symm
  change parameterDerivative (polarPolynomial B)
      (∑ i : Fin (k+1), (-1:ℤ)^i.val • fiberDerivative (polarPolynomial B) _ (w (omitDirection s i))) =
    ∑ i : Fin (k+1), (-1:ℤ)^i.val • fiberDerivative (polarPolynomial B) _
      (parameterDerivative (polarPolynomial B) (w (omitDirection s i)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, parameter_fiber_commute]

/-- Absolute exterior complex on the polar open. -/
def polarComplex : CoeffComplex K :=
  CoeffComplex.ofNonnegative (fun k => ModuleCat.of K (CoordinateForm (t+c) k (OpenRing B))) (affineD B)
    (coordinateConnection B) (fun _ => affineD_squared B) (affineD_horizontal B)

/-- The punctured-chart forms over the polar open are the true exterior
powers of its product with m invertible coordinates. -/
def polarTorusExteriorEquiv (m : ℕ) (j : ℤ) :
    ((polarComplex B).torusChart m).X j ≃ₗ[K] exteriorGrading K (OpenRing B) m (j+m) :=
  torusChartExteriorEquiv K (OpenRing B) ((cotangentBasis B).reindex finSumFinEquiv)
    (polarComplex B)
    (fun j => match j with
      | .ofNat k => ((kaehlerFormEquiv B k).symm.restrictScalars K)
      | .negSucc _ => LinearEquiv.refl _ _) m j

end PolarOpen
end
end BinomialPowerSums.ProductLogResidue.Iterated
