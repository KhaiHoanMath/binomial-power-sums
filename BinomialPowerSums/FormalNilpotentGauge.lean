module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Tactic.Abel

/-! # Formal normalization of a nilpotent-residue Euler system

For a power-series system `δY = A(x)Y`, whose residue `A(0)` is nilpotent,
we construct the unique normalized gauge `P(0) = 1` satisfying
`δP = A P - P A(0)`.  Everything is over an arbitrary characteristic-zero
field, and the coefficient algebra may be noncommutative.  In particular
the result applies to matrices and endomorphism algebras.

The construction proves that the coefficient operators `n - ad(A(0))`
are invertible; no analytic existence, geometric monodromy theorem, or
solution-space hypothesis is used.
-/

@[expose] public section

noncomputable section

namespace BinomialPowerSums.FormalNilpotentGauge

open PowerSeries

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

/-- The commutator with the residue, acting on the coefficient algebra. -/
def commutator (N : R) : Module.End K R :=
  LinearMap.mulLeft K N - LinearMap.mulRight K N

@[simp] theorem commutator_apply (N X : R) :
    commutator (K := K) N X = N * X - X * N := rfl

/-- Nilpotence of the residue implies nilpotence of its adjoint action. -/
theorem commutator_nilpotent {N : R} (hN : IsNilpotent N) :
    IsNilpotent (commutator (K := K) N) := by
  obtain ⟨q, hq⟩ := hN
  apply (LinearMap.commute_mulLeft_right N N).isNilpotent_sub
  · exact ⟨q, by simp [LinearMap.pow_mulLeft, hq]⟩
  · exact ⟨q, by simp [LinearMap.pow_mulRight, hq]⟩

/-- The coefficient operator at a positive Taylor degree. -/
def coefficientOperator (N : R) (n : ℕ) : Module.End K R :=
  algebraMap K (Module.End K R) (n : K) - commutator N

@[simp] theorem coefficientOperator_apply (N X : R) (n : ℕ) :
    coefficientOperator (K := K) N n X = (n : K) • X - (N * X - X * N) := by
  simp [coefficientOperator, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

variable [CharZero K]

/-- Every positive-degree coefficient equation has a unique solution. -/
theorem coefficientOperator_isUnit {N : R} (hN : IsNilpotent N)
    {n : ℕ} (hn : n ≠ 0) : IsUnit (coefficientOperator (K := K) N n) := by
  have hn' : IsUnit (n : K) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)
  have hc : Commute (-commutator (K := K) N)
      (algebraMap K (Module.End K R) (n : K)) :=
    (Algebra.commutes (n : K) (-commutator (K := K) N)).symm
  simpa [coefficientOperator, sub_eq_add_neg] using
    (commutator_nilpotent hN).neg.isUnit_add_left_of_commute
      (hn'.map (algebraMap K (Module.End K R))) hc

/-- The coefficient operator as a linear equivalence. -/
def coefficientEquiv {N : R} (hN : IsNilpotent N) {n : ℕ} (hn : n ≠ 0) : R ≃ₗ[K] R :=
  LinearMap.GeneralLinearGroup.toLinearEquiv (coefficientOperator_isUnit (K := K) hN hn).unit

@[simp] theorem coefficientEquiv_apply {N : R} (hN : IsNilpotent N)
    {n : ℕ} (hn : n ≠ 0) (X : R) :
    coefficientEquiv (K := K) hN hn X = coefficientOperator (K := K) N n X := by
  change ((coefficientOperator_isUnit (K := K) hN hn).unit : Module.End K R) X = _
  rw [IsUnit.unit_spec]

/-- Recursive coefficients of the normalized gauge. -/
def gaugeCoeff (A : ℕ → R) (hA : IsNilpotent (A 0)) (n : ℕ) : R :=
  Nat.strongRecOn n fun n prev =>
    if hn : n = 0 then 1 else
      (coefficientEquiv (K := K) hA hn).symm
        (∑ k : Fin n, A (n - k.val) * prev k.val k.isLt)

/-- The recursive coefficient identity, derived from the existing strong recursor. -/
theorem gaugeCoeff_rec (A : ℕ → R) (hA : IsNilpotent (A 0)) (n : ℕ) :
    gaugeCoeff (K := K) A hA n =
      if hn : n = 0 then 1 else
        (coefficientEquiv (K := K) hA hn).symm
          (∑ k : Fin n, A (n - k.val) * gaugeCoeff (K := K) A hA k.val) :=
  Nat.strongRecOn_eq _ n

@[simp] theorem gaugeCoeff_zero (A : ℕ → R) (hA : IsNilpotent (A 0)) :
    gaugeCoeff (K := K) A hA 0 = 1 := by
  rw [gaugeCoeff_rec, dif_pos rfl]

theorem gaugeCoeff_equation (A : ℕ → R) (hA : IsNilpotent (A 0))
    (n : ℕ) (hn : n ≠ 0) :
    coefficientOperator (K := K) (A 0) n (gaugeCoeff (K := K) A hA n) =
      ∑ k : Fin n, A (n - k.val) * gaugeCoeff (K := K) A hA k.val := by
  rw [← coefficientEquiv_apply hA hn, gaugeCoeff_rec, dif_neg hn]
  exact (coefficientEquiv (K := K) hA hn).apply_symm_apply _

/-- The normalized gauge as an actual noncommutative formal power series. -/
def gauge (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A)) : R⟦X⟧ :=
  mk (gaugeCoeff (K := K) (fun n => coeff n A) hA)

@[simp] theorem constantCoeff_gauge (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A)) :
    constantCoeff (gauge (K := K) A hA) = 1 := by
  simp [gauge, constantCoeff_mk]

/-- The constructed gauge is invertible in the formal power-series ring. -/
theorem gauge_isUnit (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A)) :
    IsUnit (gauge (K := K) A hA) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_gauge]
  exact isUnit_one

/-- The Euler operator, including for noncommutative coefficient rings. -/
def euler (f : R⟦X⟧) : R⟦X⟧ := mk (fun n => (n : K) • coeff n f)

omit [CharZero K] in
@[simp] theorem coeff_euler (f : R⟦X⟧) (n : ℕ) :
    coeff n (euler (K := K) f) = (n : K) • coeff n f := coeff_mk _ _

/-- Splitting off the residue in a coefficient of a Cauchy product. -/
theorem coeff_mul_split (A P : R⟦X⟧) (n : ℕ) :
    coeff n (A * P) = coeff 0 A * coeff n P +
      ∑ k : Fin n, coeff (n - k.val) A * coeff k.val P := by
  rw [coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  simp only [Prod.swap_prod_mk, Nat.sub_self]
  rw [add_comm]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun k => coeff (n - k) A * coeff k P) n).symm

/-- The gauge satisfies the differential equation coefficient by coefficient. -/
theorem gauge_equation (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A)) :
    euler (K := K) (gauge (K := K) A hA) =
      A * gauge (K := K) A hA - gauge (K := K) A hA * C (coeff 0 A) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_euler, map_sub, coeff_mul_split, coeff_mul_C]
  by_cases hn : n = 0
  · subst n
    simp [gauge]
  · have he := gaugeCoeff_equation (K := K) (fun n => coeff n A) hA n hn
    simp only [coefficientOperator_apply] at he
    simp only [gauge, coeff_mk, coeff_zero_eq_constantCoeff_apply] at he ⊢
    rw [← he]
    abel

/-- A normalized solution of the gauge equation is the constructed gauge. -/
theorem gauge_unique (A P : R⟦X⟧) (hA : IsNilpotent (coeff 0 A))
    (hP : constantCoeff P = 1)
    (he : euler (K := K) P = A * P - P * C (coeff 0 A)) :
    P = gauge (K := K) A hA := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simpa only [coeff_zero_eq_constantCoeff_apply, constantCoeff_gauge] using hP
    · apply (coefficientEquiv (K := K) hA hn).injective
      rw [coefficientEquiv_apply, coefficientEquiv_apply]
      have hen := congrArg (coeff n) he
      rw [coeff_euler, map_sub, coeff_mul_split, coeff_mul_C] at hen
      have hrec := gaugeCoeff_equation (K := K) (fun n => coeff n A) hA n hn
      simp only [gauge, coeff_mk]
      rw [hrec, coefficientOperator_apply, hen]
      have hs : (∑ k : Fin n, coeff (n - k.val) A * coeff k.val P) =
          ∑ k : Fin n, coeff (n - k.val) A * gaugeCoeff (K := K)
            (fun n => coeff n A) hA k.val := by
        apply Finset.sum_congr rfl
        intro k _
        rw [ih k.val k.isLt]
        simp only [gauge, coeff_mk]
      rw [hs, coeff_zero_eq_constantCoeff_apply]
      abel

/-- Existence and uniqueness of an invertible normalized formal gauge. -/
theorem existsUnique_gauge (A : R⟦X⟧) (hA : IsNilpotent (coeff 0 A)) :
    ∃! P : R⟦X⟧, constantCoeff P = 1 ∧ IsUnit P ∧
      euler (K := K) P = A * P - P * C (coeff 0 A) := by
  refine ⟨gauge (K := K) A hA,
    ⟨constantCoeff_gauge A hA, gauge_isUnit A hA, gauge_equation A hA⟩, ?_⟩
  intro P hP
  exact gauge_unique A P hA hP.1 hP.2.2

end BinomialPowerSums.FormalNilpotentGauge
