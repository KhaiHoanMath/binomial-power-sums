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
universe u
variable {K A S : Type u} [Field K] [CommRing A] [CommRing S] [Algebra K A] [Algebra K S]

private abbrev Compatible (a : Algebra A S) : Prop :=
  letI := a
  IsScalarTower K A S

private def intrinsic (a : Algebra A S) (h : Compatible (K:=K) a) (n w : ℕ) :
    Submodule K (⋀[S]^n Ω[S⁄K]) :=
  letI := a
  letI : IsScalarTower K A S := h
  weightSpace (K:=K) (A:=A) (divisorialUnit (A:=A) (S:=S)) n w

/-- Explicit transport avoids changing the tower proof independently of the
algebra action on the exterior Kähler module. -/
private theorem intrinsic_eq {a₁ a₂ : Algebra A S} (h : a₁=a₂)
    (h₁ : Compatible (K:=K) a₁) (h₂ : Compatible (K:=K) a₂) (n w : ℕ) :
    intrinsic a₁ h₁ n w = intrinsic a₂ h₂ n w := by
  subst a₂
  rfl

variable [Algebra A S] [IsScalarTower K A S]

/-- The local linear space of the scheme-level definition is the actual
intrinsic divisorial lattice on the punctured ring of an affine chart. -/
set_option maxHeartbeats 1800000 in
theorem ringWeight_toAlgHom (n w : ℕ) :
    ringWeight (IsScalarTower.toAlgHom K A S) n w =
      weightSpace (K:=K) (A:=A) (divisorialUnit (A:=A) (S:=S)) n w := by
  let f := IsScalarTower.toAlgHom K A S
  let a := f.toRingHom.toAlgebra
  have h : Compatible (K:=K) a := by
    let : Algebra A S := a
    exact IsScalarTower.of_algebraMap_eq (fun c => (f.commutes c).symm)
  exact intrinsic_eq (K:=K) (a₁:=a) (a₂:=‹Algebra A S›) toAlgebra_algebraMap h ‹IsScalarTower K A S› n w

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
