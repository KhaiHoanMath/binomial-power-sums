import BinomialPowerSums.DivisorialLogSheaf
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.RingHom.Flat

/-! # Adapted affine opens on the compactification

The coordinate algebra is the algebra of sections on the actual open.
A normal equation may become a unit after shrinking the chart.
-/

namespace BinomialPowerSums.DivisorialLog
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite KaehlerDifferential
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false

/-- An affine open with flat, formally étale coordinates and normal
directions whose product cuts out the complement of `U`. This also
allows localization at all nonzero polynomials in a parameter. -/
structure Adapted (p : X ⟶ Spec (.of K)) (U V : Opens X) where
  affine : IsAffineOpen V
  dim : ℕ
  I : Type u
  [finite : Fintype I]
  coords : Fin dim → (SchemeForms.regularAlgebras p).obj (op V)
  normal : I ↪ Fin dim
  etale : (MvPolynomial.aeval (R := K) coords).toRingHom.FormallyEtale ∧
    (MvPolynomial.aeval (R := K) coords).toRingHom.Flat
  prime : ∀ i, Prime (coords (normal i)) ∨ IsUnit (coords (normal i))
  regular : ∀ i, IsLeftRegular (coords (normal i))
  cut : V ⊓ U = X.basicOpen (∏ i, coords (normal i))

attribute [instance] Adapted.finite

namespace Adapted
variable {p : X ⟶ Spec (.of K)} {U V : Opens X} (C : Adapted p U V)

abbrev equation (i : C.I) : (SchemeForms.regularAlgebras p).obj (op V) := C.coords (C.normal i)

/-- The differentials of the coordinates form a basis over the chart algebra. -/
theorem exactCoframe :
    let A := (SchemeForms.regularAlgebras p).obj (op V)
    ∃ b : Module.Basis (Fin C.dim) A Ω[A⁄K], ∀ i, b i = D K A (C.coords i) := by
  let A := (SchemeForms.regularAlgebras p).obj (op V)
  let := (MvPolynomial.aeval (R := K) C.coords).toRingHom.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin C.dim) K) A :=
    IsScalarTower.of_algebraMap_eq fun a => by
      change algebraMap K A a = (MvPolynomial.aeval C.coords) (algebraMap K (MvPolynomial (Fin C.dim) K) a)
      rw [MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  have : Algebra.FormallyEtale (MvPolynomial (Fin C.dim) K) A := C.etale.1
  let P := MvPolynomial (Fin C.dim) K
  let e := tensorKaehlerEquivOfFormallyEtale K P A
  refine ⟨((mvPolynomialBasis K (Fin C.dim)).baseChange A).map e, ?_⟩
  intro i
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, mvPolynomialBasis_apply]
  change tensorKaehlerEquivOfFormallyEtale K P A _ = _
  rw [tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul, map_D]
  exact congrArg (D K A) (MvPolynomial.aeval_X C.coords i)

end Adapted
end
end BinomialPowerSums.DivisorialLog
