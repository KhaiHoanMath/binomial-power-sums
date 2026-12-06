import BinomialPowerSums.LogBoundaryLiftActions

/-! # Parameter differentiation on a split Laurent chart

A derivation of the base extends along the punctured product with the line
by killing its coordinate. On the logarithmic frame the resulting Lie
derivative differentiates the coefficients of each Laurent monomial. -/

namespace BinomialPowerSums.LogBoundary.SplitDivisor
noncomputable section
open KaehlerDifferential ProductLogResidue ProductLogResidue.SplitLaurent LaurentPolynomial
open scoped TensorProduct Polynomial ExteriorAlgebra LaurentPolynomial Classical
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
local notation "L" => A[T;T⁻¹]

/-- Extend a derivation in the base directions along the punctured product
by setting its normal logarithmic component to zero. -/
def laurentLift (δ : Derivation R A A) : Derivation R L L :=
  (((((Algebra.linearMap A L).comp δ.liftKaehlerDifferential).liftBaseChange L).comp
    ((LinearMap.fst L _ _).comp (laurentCotangentSplit R A).symm.toLinearMap))).compDer (D R L)

theorem laurentLift_monomial (δ : Derivation R A A) (a : A) (n : ℤ) :
    laurentLift δ (C a * T n) = C (δ a) * T n := by
  change ((Algebra.linearMap A L).comp δ.liftKaehlerDifferential).liftBaseChange L
    (((laurentCotangentSplit R A).symm (D R L (C a * T n))).1) = _
  rw [← laurentCotangentSplit_D_C_mul_T,LinearEquiv.symm_apply_apply,LinearMap.liftBaseChange_tmul]
  simp only [LinearMap.comp_apply,Derivation.liftKaehlerDifferential_comp_D,Algebra.linearMap_apply,
    smul_eq_mul]
  exact mul_comm _ _

/-- Every Laurent coefficient of the genuine derivation is differentiated
by the original derivation. -/
theorem laurentLift_coeff (δ : Derivation R A A) (f : L) (e : ℤ) :
    (laurentLift δ f).coeff e = δ (f.coeff e) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp,hq]
  | C_mul_T n a =>
    rw [laurentLift_monomial,← single_eq_C_mul_T,← single_eq_C_mul_T]
    change (Finsupp.single n (δ a)) e = δ ((Finsupp.single n a) e)
    by_cases h : e=n
    · simp [h]
    · simp [Finsupp.single_eq_of_ne h]

variable {K : Type*} [Field K] [Algebra K A] {d : ℕ}

/-- The coefficientwise lift commutes with all spatial derivations on the
punctured product whenever the original lift commutes in the base frame. -/
theorem laurentLift_commutes (b : Module.Basis (Fin d) A Ω[A⁄K]) (δ : Derivation R A A)
    (hδ : ∀ i, Function.Commute δ (frameDerivative b i)) (i : Fin (d+1)) :
    Function.Commute (laurentLift δ) (frameDerivative (orderedFrame b) i) := by
  intro x
  ext e
  induction i using Fin.cases with
  | zero => rw [laurentLift_coeff,frameDerivative_normal,frameDerivative_normal,laurentLift_coeff,map_zsmul]
  | succ i => rw [laurentLift_coeff,frameDerivative_tangent,frameDerivative_tangent,laurentLift_coeff,hδ i]

end
end BinomialPowerSums.LogBoundary.SplitDivisor
