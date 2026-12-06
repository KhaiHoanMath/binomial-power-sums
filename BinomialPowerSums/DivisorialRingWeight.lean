import BinomialPowerSums.DivisorialLogSheaf
import BinomialPowerSums.DivisorialLogEquations
import BinomialPowerSums.LogBoundaryDifferential

/-! # Identifying the scheme generator lattice with its chart lattice

The scheme construction obtains an algebra action from the restriction
homomorphism. On a localization chart, that action is equal to its canonical
algebra structure. Transporting the tower and the lattice together compares
the two constructions as literal submodules of the same exterior power. -/

namespace BinomialPowerSums.DivisorialLog
open LogBoundary KaehlerDifferential
open scoped ExteriorAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {K A S : Type u} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]

private abbrev Compatible (a : Algebra A S) : Prop :=
  letI := a
  IsScalarTower K A S

variable [algAS : Algebra A S] [tower : IsScalarTower K A S]

private theorem scalar_map_algebra :
    (IsScalarTower.toAlgHom K A S).toRingHom.toAlgebra = ‹Algebra A S› := by
  change (algebraMap A S).toAlgebra = _
  exact toAlgebra_algebraMap

omit [Algebra A S] [IsScalarTower K A S] in
private theorem weight_membership (f : A →ₐ[K] S) (a : Algebra A S)
    (h : Compatible (K:=K) a) (e : f.toRingHom.toAlgebra = a) (n w : ℕ) (x : ⋀[S]^n Ω[S⁄K]) :
    letI : Algebra A S := a
    letI : IsScalarTower K A S := h
    x ∈ ringWeight f n w ↔ x ∈ weight (K:=K) (A:=A) (divisorialUnit (A:=A) (S:=S)) n w := by
  subst a
  rfl

set_option smartUnfolding false in
attribute [local irreducible] ringWeight LogBoundary.weight LogBoundary.divisorialUnit in
/-- The local linear space of the scheme-level definition is the actual
intrinsic divisorial lattice on the punctured ring of an affine chart. -/
theorem ringWeight_toAlgHom (n w : ℕ) :
    ringWeight (IsScalarTower.toAlgHom K A S) n w =
      weightSpace (K:=K) (A:=A) (divisorialUnit (A:=A) (S:=S)) n w := by
  apply Submodule.ext
  intro x
  change x ∈ ringWeight (IsScalarTower.toAlgHom K A S) n w ↔
    x ∈ weight (K:=K) (A:=A) (divisorialUnit (A:=A) (S:=S)) n w
  exact @weight_membership K A S _ _ _ _ _ (IsScalarTower.toAlgHom K A S) algAS tower
    (scalar_map_algebra (K:=K) (A:=A) (S:=S)) n w x

/-- On a chart with a list of regular equations which are prime or units, the
scheme-level weight consists of forms logarithmic in that very list. -/
theorem ringWeight_prime_or_unit {I : Type u} [Fintype I] (t : I → A)
    [IsLocalization.Away (∏ i, t i) S] (ht : ∀ i, Prime (t i) ∨ IsUnit (t i))
    (hreg : ∀ i, IsLeftRegular (t i)) (n w : ℕ) :
    ringWeight (IsScalarTower.toAlgHom K A S) n w =
      weightSpace (K:=K) (A:=A) (equationUnit (S:=S) t) n w := by
  rw [ringWeight_toAlgHom]
  exact congrArg (Submodule.restrictScalars K)
    (divisorialWeight_eq_primeEquations_of_regular_prime_or_unit (K:=K) (S:=S) t ht hreg n w)

end
end BinomialPowerSums.DivisorialLog
