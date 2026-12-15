import BinomialPowerSums.SeedRamifiedBlocks

/-! # A logarithmic solution family gives a nilpotent frame

Assume the pulled-back module has enough horizontal functionals
polynomial in the logarithm, of degree below `b`. The field rank is
tested on a single rational basis. All logarithmic coefficients of all
functionals together give a frame with constant nilpotent matrix killed
by the `b`th power.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

open Polynomial
variable {e n d b : ℕ} {he : 0 < e} {V : Type} [AddCommGroup V] [Module QK V]
  {ι : Type} {D : Connection QK V}

/-- Matrix of coefficients of polynomial functionals on a rational basis. -/
def coefficientMatrix (B : Module.Basis (Fin n) QK V) (σ : Fin d ≃ ι × Fin b)
    (P : ι → V →+ L[X]) : Matrix (Fin d) (Fin n) L :=
  Matrix.of fun i j => (P (σ i).1 (B j)).coeff (σ i).2.val

theorem coefficientMatrix_rank (B : Module.Basis (Fin n) QK V)
    (σ : Fin d ≃ ι × Fin b) (P : ι → V →+ L[X])
    (hdeg : ∀ i v k, b ≤ k → (P i v).coeff k = 0)
    (hrank : ∀ c : Fin n → L, (∀ i, ∑ j, P i (B j) * C (c j) = 0) → c = 0) :
    ∃ N, N * coefficientMatrix B σ P = (1 : Matrix (Fin n) (Fin n) L) := by
  apply matrix_left_inverse
  intro c hc
  apply hrank
  intro i
  apply Polynomial.ext
  intro k
  rw [finsetSum_coeff,coeff_zero]
  simp only [coeff_mul_C]
  by_cases hk : k < b
  · have hi := congrFun hc (σ.symm (i,⟨k,hk⟩))
    simpa only [coefficientMatrix,Matrix.mulVec_apply,dotProduct,Matrix.row,
      Matrix.of_apply,Equiv.apply_symm_apply,Pi.zero_apply] using hi
  · exact Finset.sum_eq_zero fun j _ => by rw [hdeg _ _ _ (by omega),zero_mul]

/-- A nilpotent frame on a specified cover. -/
def HasFrameAt (he : 0 < e) (D : Connection QK V) (b : ℕ) : Prop :=
  ∃ (n d : ℕ) (F : Frame he n d V) (A : PowerSeries (Matrix (Fin d) (Fin d) ℂ)),
    F.IsLogarithmic D A ∧ (PowerSeries.coeff 0 A)^b = 0

theorem HasFrameAt.hasFrame (h : HasFrameAt he D b) : HasFrame D b := ⟨e,he,h⟩

/-- Construction of a ramified logarithmic frame from polynomial solutions.
The rank test only concerns Laurent scalars, which suffice for the stacked matrix. -/
theorem hasFrame_of_polynomials [Fintype ι] (he : 0 < e)
    (B : Module.Basis (Fin n) QK V) (P : ι → V →+ L[X])
    (hscalar : ∀ i a v, P i (a • v) = C (pull he (baseMap a)) * P i v)
    (heuler : ∀ i v k, (e : L) * (P i (z • D.deriv v)).coeff k =
      x * ((P i v).coeff k)′ + (k+1 : L) * (P i v).coeff (k+1))
    (hdeg : ∀ i v k, b ≤ k → (P i v).coeff k = 0)
    (hrank : ∀ c : Fin n → L, (∀ i, ∑ j, P i (B j) * C (c j) = 0) → c = 0) :
    HasFrameAt he D b := by
  let σ := (Fintype.equivFin (ι × Fin b)).symm
  obtain ⟨N,hN⟩ := coefficientMatrix_rank B σ P hdeg hrank
  let F : Frame he n (Fintype.card (ι × Fin b)) V := ⟨B,coefficientMatrix B σ P,N,hN⟩
  have hc (v : V) (i) : F.coord v i = (P (σ i).1 v).coeff (σ i).2.val := by
    change (coefficientMatrix B σ P).mulVec (fun j => pull he (baseMap (B.repr v j))) i = _
    conv_rhs => rw [← B.sum_repr v]
    rw [Matrix.mulVec_apply,dotProduct,map_sum,finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hscalar,coeff_C_mul,mul_comm]
    rfl
  refine ⟨n,_,F,PowerSeries.C (blocks σ),?_,?_⟩
  · intro v i
    rw [series_blocks_coeff σ (F.coord v) (fun j => P j v) (hc v) (fun j => hdeg j v),hc,hc]
    exact heuler _ _ _
  · simp [PowerSeries.coeff_C,blocks_pow]

end
end BinomialPowerSums.GeometricObstruction.Ramified
