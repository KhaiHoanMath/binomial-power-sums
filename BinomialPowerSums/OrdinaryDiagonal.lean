import BinomialPowerSums.DiagonalProducts

/-! # Explicit rational diagonals for the binomial rows

The full coefficient array with weights `e^k` is the Taylor expansion of
`1 / (∏ᵢ(1-Xᵢ) − e ∏ᵢXᵢ)`. On the diagonal, the independent binomial
factors become powers of a single binomial coefficient.
-/

namespace BinomialPowerSums.RationalDiagonals

open Finset MvPowerSeries

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def partialColumns (e : ℚ) (m : ℕ) : MvPowerSeries ι ℚ :=
  ∑ k ∈ range (m+1), C (e^k) * column k

/-- Denominator of the generating function of a signed binomial array. -/
def arrayDenominator (e : ℚ) : MvPolynomial ι ℚ :=
  (∏ i, (1-MvPolynomial.X i)) - MvPolynomial.C e * ∏ i, MvPolynomial.X i

omit [DecidableEq ι] in
private theorem denominator_coe (e : ℚ) :
    ((arrayDenominator e : MvPolynomial ι ℚ) : MvPowerSeries ι ℚ) =
        (∏ i, (1-X i)) - C e * ∏ i, X i := by
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  simp only [arrayDenominator, map_sub, map_prod, map_one, map_mul]
  simp

private theorem partial_equation (e : ℚ) (m : ℕ) :
    ((arrayDenominator e : MvPolynomial ι ℚ) : MvPowerSeries ι ℚ) * partialColumns e m =
    1 - C (e^(m+1)) * (∏ i, X i) * column m := by
  let P : MvPowerSeries ι ℚ := ∏ i, (1-X i)
  let V : MvPowerSeries ι ℚ := ∏ i, X i
  rw [denominator_coe]
  change (P-C e*V)*partialColumns e m = 1 - C (e^(m+1))*V*column m
  induction m with
  | zero =>
    simp [partialColumns, sub_mul, P, column_zero]
  | succ m ih =>
    rw [show partialColumns e (m+1) = partialColumns e m + C (e^(m+1))*column (m+1) from
      sum_range_succ .., mul_add, ih]
    have h : P * column (m+1) = V * column m := column_succ m
    rw [pow_succ e (m+1), map_mul]
    linear_combination C (e^(m+1))*h

omit [Fintype ι] in
private theorem coeff_mul_local {d : ι →₀ ℕ} (g f f' : MvPowerSeries ι ℚ)
    (hf : ∀ v ≤ d, coeff v f = coeff v f') : coeff d (g*f) = coeff d (g*f') := by
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro v hv
  have hd := mem_antidiagonal.mp hv
  rw [hf v.2 (by rw [← hd]; exact le_add_left le_rfl)]

/-- The full array of products of binomial coefficients sharing a lower index. -/
def binomialArray (i₀ : ι) (e : ℚ) : MvPowerSeries ι ℚ :=
  fun d => ∑ k ∈ range (d i₀+1), e^k * coeff d (column k)

omit [DecidableEq ι] in
private theorem column_vanish {k : ℕ} (v : ι →₀ ℕ) (i₀ : ι) (h : v i₀ < k) :
    coeff v (column k) = 0 := by
  change (∏ i, ((v i).choose k : ℚ)) = 0
  apply Finset.prod_eq_zero (mem_univ i₀)
  simp [Nat.choose_eq_zero_of_lt h]

omit [DecidableEq ι] in
private theorem coeff_partial_stable (i₀ : ι) (e : ℚ) (d : ι →₀ ℕ) (m : ℕ) (hm : d i₀ ≤ m) :
    coeff d (binomialArray i₀ e) = coeff d (partialColumns e m) := by
  simp only [partialColumns, map_sum, coeff_C_mul]
  apply sum_subset (range_mono (by omega : d i₀ + 1 ≤ m + 1))
  intro k _ hk
  simp [column_vanish d i₀ (show d i₀ < k from by simpa using hk)]

theorem denominator_mul_array (i₀ : ι) (e : ℚ) :
    ((arrayDenominator e : MvPolynomial ι ℚ) : MvPowerSeries ι ℚ) * binomialArray i₀ e = 1 := by
  ext d
  let m := d i₀+1
  rw [coeff_mul_local _ _ (partialColumns e m) (fun v hv => coeff_partial_stable i₀ e v m
      ((hv i₀).trans (Nat.le_succ _))), partial_equation, map_sub]
  have hv (v : ι →₀ ℕ) (h : v ≤ d) : coeff v (column m) = coeff v 0 := by
    rw [column_vanish v i₀ (show v i₀ < m from Nat.lt_succ_of_le (h i₀)), map_zero]
  rw [coeff_mul_local _ _ _ hv, mul_zero, map_zero, sub_zero]

theorem denominator_regular (i₀ : ι) (e : ℚ) :
    constantCoeff ((arrayDenominator e : MvPolynomial ι ℚ) : MvPowerSeries ι ℚ) = 1 := by
  have h := congrArg constantCoeff (denominator_mul_array i₀ e)
  rw [map_mul, map_one] at h
  have h₀ : constantCoeff (binomialArray i₀ e) = 1 := by
    change (∑ k ∈ range ((0:ι →₀ ℕ) i₀ + 1), e^k * coeff 0 (column k)) = _
    simp [column, coeff_apply, separated]
  simpa [h₀] using h

/-- The ordinary binomial power sum is the diagonal of the displayed rational
function, for every positive exponent. -/
theorem ordinary_isRationalDiagonalGerm (r : ℕ) (hr : 0 < r) :
    IsRationalDiagonalGerm (fun n => (ordinary r n : ℚ)) := by
  let i₀ : Fin r := ⟨0, hr⟩
  refine ⟨r, 0, 1, arrayDenominator 1, binomialArray i₀ 1,
    by rw [denominator_regular i₀]; norm_num, ?_, fun n _ => ?_⟩
  · simpa using denominator_mul_array i₀ 1
  · change (ordinary r n : ℚ) = binomialArray i₀ 1 (diagonalIndex r n)
    simp [ordinary, binomialArray, diagonalIndex, column, separated, coeff_apply]

/-- In an ordinary rational companion combination, being a rational diagonal
up to finitely many terms is equivalent to having only the scalar term. -/
theorem ordinary_diagonal_iff (r J : ℕ) (hr : 0 < r) (c : ℕ → ℚ) (hc : c J ≠ 0)
    (u : ℕ → ℚ) {N : ℕ}
    (hu : ∀ n ≥ N, u n = ∑ j ∈ range (J+1), c j * Companions.ordinaryCompanion r j n) :
    IsRationalDiagonalGerm u ↔ J = 0 := by
  constructor
  · intro h
    exact (ordinary_bounded_denominators_iff r J hr c hc u hu).2.2.mp h.globallyBounded
  · rintro rfl
    exact (ordinary_isRationalDiagonalGerm r hr).smul_of_tail (c 0)
      (N := N) (fun n hn => by simpa using hu n hn)

/-- For the alternating family, every rational diagonal germ in the companion
range lies on the scalar line. -/
theorem alternating_diagonal_implies_scalar (r J : ℕ) (hr : 2*J+1 < r) (c : ℕ → ℚ) (hc : c J ≠ 0)
    (u : ℕ → ℚ) {N : ℕ}
    (hu : ∀ n ≥ N, u n = ∑ j ∈ range (J+1), c j * Companions.alternatingCompanion r j n)
    (h : IsRationalDiagonalGerm u) : J = 0 :=
  (alternating_bounded_denominators_iff r J hr c hc u hu).2.2.mp h.globallyBounded

end

end BinomialPowerSums.RationalDiagonals
