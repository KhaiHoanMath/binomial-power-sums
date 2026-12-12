import BinomialPowerSums.CommonBasis
import BinomialPowerSums.Lucas
import BinomialPowerSums.AlternatingIntervals
import BinomialPowerSums.AlternatingShiftedLifting
import BinomialPowerSums.DifferentialWindows
import BinomialPowerSums.RationalDifferentialOrder
import BinomialPowerSums.OreProduct
import BinomialPowerSums.DifferentialRightFactors

/-! # The rational inhomogeneous ideal and the extra differential order

## Recovering the initial rows of a recurrence on the seed

A backward polynomial recurrence of either seed on a tail already holds on
every row, provided terms with negative indices are omitted. For the ordinary
sum we take the row at `2p+b` minus twice the row at `p+b`. Lucas's congruence
cancels all terms whose shifted index would be negative at `b`. The surviving
factor is `Fᵣ(2) - 2 Fᵣ(1) = 2^r - 2`. For the alternating sum the single
row at `p+b` suffices by cancellation on the odd residual row.

This applies even when the seed itself is the solution under consideration,
so no positive companion index or nontrivial denominator growth is needed.
-/

namespace BinomialPowerSums.DifferentialBound

open Filter Finset Polynomial ArithmeticTransfer Companions

private theorem shift_error (Q : ℚ[X]) (a b : ℕ) (v : ℕ → ℤ) :
    Tracks (fun p : ℕ ↦ (Q.eval ((a*p+b:ℕ):ℚ) - Q.eval (b:ℚ)) * (v p:ℚ)) 0 := by
  have H := OrdinaryDigitExpansion.tracks_polynomial
    (Q.comp (C (a:ℚ) * X + C (b:ℚ)))
  simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add] at H
  filter_upwards [H] with p hp hprime
  let : Fact p.Prime := ⟨hprime⟩
  rw [sub_zero, padicNorm.mul, Nat.cast_add, Nat.cast_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _))
    (hp hprime)

private theorem recover_rows {m : ℕ} {P : Fin (m+1) → ℚ[X]} (f : ℕ → ℤ)
    (A B κ : ℚ) (hκ : κ ≠ 0)
    (hres : ∀ b i : ℕ, Tracks
      (fun p : ℕ ↦ A * (f (2*p+b-i):ℚ) + B * (f (p+b-i):ℚ))
      (if i ≤ b then κ * (f (b-i):ℚ) else 0))
    (h : CommonBasis.SolvesBackward P (fun n ↦ (f n : ℚ))) :
    EulerEquation P (fun n ↦ (f n : ℚ)) := by
  intro b
  let x (i : Fin (m+1)) (p : ℕ) :=
    A * ((P i).eval ((2*p+b:ℕ):ℚ) * (f (2*p+b-i.val):ℚ)) +
    B * ((P i).eval ((p+b:ℕ):ℚ) * (f (p+b-i.val):ℚ))
  let y (i : Fin (m+1)) :=
    κ * (if i.val ≤ b then (P i).eval (b:ℚ) * (f (b-i.val):ℚ) else 0)
  have hxy (i : Fin (m+1)) : Tracks (x i) (y i) := by
    have h₂ := (Tracks.const A).mul (shift_error (P i) 2 b (fun p ↦ f (2*p+b-i.val)))
    have h₁ := (Tracks.const B).mul (shift_error (P i) 1 b (fun p ↦ f (p+b-i.val)))
    have hc := (Tracks.const ((P i).eval (b:ℚ))).mul (hres b i.val)
    convert hc.add (h₂.add h₁) using 1
    · funext p
      dsimp only [x]
      rw [one_mul]
      ring
    · dsimp only [y]
      split_ifs <;> ring
  have hz : ∀ᶠ p in atTop, p.Prime → ∑ i, x i p = 0 := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop N] with p hp _
    simp only [x, sum_add_distrib, ← mul_sum, hN (2*p+b) (by omega), hN (p+b) (by omega),
      mul_zero, add_zero]
  have he := (Tracks.sum hxy).zero_of_eventually_zero hz
  dsimp only [y] at he
  rw [← mul_sum] at he
  exact (mul_eq_zero.mp he).resolve_left hκ

private theorem ordinary_boundary {r : ℕ} (hr : 2 ≤ r) (b i : ℕ) :
    Tracks (fun p : ℕ ↦ (ordinary r (2*p+b-i):ℚ) - 2 * (ordinary r (p+b-i):ℚ))
      (if i ≤ b then ((ordinary r 2:ℚ)-4) * (ordinary r (b-i):ℚ) else 0) := by
  filter_upwards [eventually_gt_atTop (b+i)] with p hp hprime
  let : Fact p.Prime := ⟨hprime⟩
  let z : ℤ := (ordinary r (2*p+b-i):ℤ) - 2 * (ordinary r (p+b-i):ℤ) -
    (if i ≤ b then ((ordinary r 2:ℤ)-4) * (ordinary r (b-i):ℤ) else 0)
  have hz : (z : ZMod p) = 0 := by
    dsimp [z]
    push_cast
    by_cases hi : i ≤ b
    · rw [if_pos hi, show 2*p+b-i = p*2+(b-i) by omega,
        show p+b-i = p*1+(b-i) by omega, ordinary_lucas hprime (by omega : 0 < r) _ _ (by omega),
        ordinary_lucas hprime (by omega : 0 < r) _ _ (by omega), ordinary_at_one]
      push_cast
      ring
    · rw [if_neg hi, show 2*p+b-i = p*1+(p+b-i) by omega,
        ordinary_lucas hprime (by omega : 0 < r) _ _ (by omega), ordinary_at_one]
      push_cast
      ring
  have hnorm := (padicNorm.int_lt_one_iff (p := p) z).mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hz)
  by_cases hi : i ≤ b <;> simpa [z,hi] using hnorm

/-- Every eventual polynomial backward equation of the ordinary seed, for
exponent at least two, holds with zero extension to negative indices. -/
theorem ordinary_eulerEquation_of_tail {r m : ℕ} (hr : 2 ≤ r) {P : Fin (m+1) → ℚ[X]}
    (h : CommonBasis.SolvesBackward P (fun n ↦ (BinomialPowerSums.ordinary r n:ℚ))) :
    EulerEquation P (fun n ↦ (BinomialPowerSums.ordinary r n:ℚ)) := by
  have he : (BinomialPowerSums.ordinary r 2:ℚ) = 2^r + 2 := by
    simp [BinomialPowerSums.ordinary, sum_range_succ]
    ring
  have hk : (BinomialPowerSums.ordinary r 2:ℚ)-4 ≠ 0 := by
    have hgt := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hr
    linarith
  let f := fun n ↦ (BinomialPowerSums.ordinary r n:ℤ)
  have h' : CommonBasis.SolvesBackward P (fun n ↦ (f n : ℚ)) := by simpa [f] using h
  have hr' := recover_rows f 1 (-2) _ hk (fun b i ↦ by
    simpa [f, sub_eq_add_neg] using ordinary_boundary hr b i) h'
  simpa [f] using hr'

private theorem alternating_boundary {s : ℕ} (b i : ℕ) :
    Tracks (fun p : ℕ ↦ (alternating (s+1) (p+b-i):ℚ))
      (if i ≤ b then (alternating (s+1) 1:ℚ) * (alternating (s+1) (b-i):ℚ) else 0) := by
  by_cases hi : i ≤ b
  · simpa [hi, Nat.add_sub_assoc hi] using alternatingCompanion_tracks s 0 (b-i)
  rw [if_neg hi]
  filter_upwards [eventually_gt_atTop (2*i+2)] with p hp hprime
  let : Fact p.Prime := ⟨hprime⟩
  let n := p+b-i
  let t := 2*n-p
  have ht : t < p := by dsimp [t,n]; omega
  have hn : p+t = 2*n := by dsimp [t,n]; omega
  have hodd : Odd t := by
    obtain ⟨k,hk⟩ := hprime.odd_of_ne_two (by omega)
    exact ⟨n-k-1, by omega⟩
  have he := alternating_upper_residue_row p t s hprime ht hodd (fun _ ↦ 0)
    (fun _ _ _ ↦ rfl)
  rw [hn] at he
  have hz := congrArg PowerSeries.constantCoeff he
  rw [constantCoeff_row, map_zero] at hz
  rw [sub_zero, padicNorm.int_lt_one_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (alternating (s+1) n:ZMod p) = 0
  rw [alternating, Int.cast_mul, hz, mul_zero]

/-- The alternating seed has the same exact recovery property. -/
theorem alternating_eulerEquation_of_tail {r m : ℕ} (hr : 2 ≤ r) {P : Fin (m+1) → ℚ[X]}
    (h : CommonBasis.SolvesBackward P (fun n ↦ (BinomialPowerSums.alternating r n:ℚ))) :
    EulerEquation P (fun n ↦ (BinomialPowerSums.alternating r n:ℚ)) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hk : (BinomialPowerSums.alternating (s+1) 1:ℚ) ≠ 0 := by
    simpa using (alternatingCompanion_seed_pos s 0 (by omega)).ne'
  exact recover_rows (BinomialPowerSums.alternating (s+1)) 0 1 _ hk
    (fun b i ↦ by simpa using alternating_boundary (s := s) b i) h

end BinomialPowerSums.DifferentialBound

/-! ## Euler rows for inhomogeneous differential equations

We keep track of the value of a fixed differential operator, including its
finite initial coefficients. Multiplication by a common denominator and a
power of the variable gives a power series. Its rows are polynomial backward
recurrences, and they vanish eventually precisely when the cleared output
is a polynomial. An additional arbitrary polynomial multiplier allows the
right hand side of the original equation to have poles.
-/

namespace BinomialPowerSums.DifferentialBound

open Polynomial Finset DifferentialEquation Filter
open scoped LaurentSeries PowerSeries RatFunc HahnSeries

noncomputable section

private abbrev K := RatFunc ℚ
private abbrev E := LaurentSeries ℚ

/-- Value of a rational differential operator, with coefficients on the left. -/
def operatorValue {μ : ℕ} (R : Fin (μ+1) → RatFunc ℚ) (f : Series) : LaurentSeries ℚ :=
  ∑ i, (R i : LaurentSeries ℚ) *
    ((((PowerSeries.derivative ℚ)^[i.val]) f : Series) : LaurentSeries ℚ)

/-- The rational inhomogeneous condition on the formal Laurent expansion. -/
def RationalOutput {μ : ℕ} (R : Fin (μ+1) → RatFunc ℚ) (f : Series) : Prop :=
  ∃ z : RatFunc ℚ, operatorValue R f = (z : LaurentSeries ℚ)

/-- The coefficient at the output index, truncated at the input boundary. -/
def eulerRow {m : ℕ} (P : Fin (m+1) → ℚ[X]) (u : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ i, if i.val ≤ n then (P i).eval (n:ℚ) * u (n-i.val) else 0

private def encodedRow (A : Polynomial ℚ[X]) (u : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ range (n+1), (A.coeff i).eval (n:ℚ) * u (n-i)

private theorem encoded_term (μ k : ℕ) (hk : k ≤ μ) (P : ℚ[X]) :
    ∃ A : Polynomial ℚ[X], ∀ u n,
      PowerSeries.coeff n (PowerSeries.X^μ *
        ((P : Series) * ((PowerSeries.derivative ℚ)^[k]) (PowerSeries.mk u))) =
        encodedRow A u n := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨A,hA⟩ := hp
    obtain ⟨B,hB⟩ := hq
    refine ⟨A+B,fun u n ↦ ?_⟩
    rw [Polynomial.coe_add, add_mul, mul_add, map_add, hA, hB]
    simp [encodedRow, add_mul, sum_add_distrib]
  | monomial l a =>
    let i := μ-k+l
    let S := C a * (descPochhammer ℚ k).comp (X-C (i:ℚ))
    refine ⟨monomial i S, fun u n ↦ ?_⟩
    have hleft (f : Series) : PowerSeries.X^μ * (((monomial l a : ℚ[X]) : Series) * f) =
        PowerSeries.C a * (PowerSeries.X^(μ+l) * f) := by
      rw [← C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
        Polynomial.coe_X, pow_add]
      ring
    rw [hleft, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', encodedRow]
    by_cases hi : i ≤ n
    · rw [sum_eq_single i]
      · simp only [coeff_monomial_same, S, eval_mul, eval_C, eval_comp, eval_sub, eval_X,
          ← Nat.cast_sub hi, descPochhammer_eval_eq_descFactorial]
        by_cases hn : μ+l ≤ n
        · rw [if_pos hn, PowerSeries.coeff_iterate_derivative, PowerSeries.coeff_mk,
            show n-i = (n-(μ+l))+k by dsimp [i]; omega, Nat.add_descFactorial_eq_ascFactorial]
          ring
        · rw [if_neg hn, Nat.descFactorial_eq_zero_iff_lt.mpr (by dsimp [i]; omega)]
          simp
      · intro j _ hj
        simp [coeff_monomial, Ne.symm hj]
      · exact fun h ↦ False.elim (h (mem_range.mpr (by omega)))
    · rw [if_neg (by dsimp [i] at hi; omega), mul_zero]
      symm
      apply sum_eq_zero
      intro j hj
      have hji : i ≠ j := by have := mem_range.mp hj; omega
      simp [coeff_monomial, hji]

private theorem encode_polynomial {μ : ℕ} (P : Fin (μ+1) → ℚ[X]) :
    ∃ m, ∃ Q : Fin (m+1) → ℚ[X], ∀ u : ℕ → ℚ,
      PowerSeries.X^μ * (∑ i, (P i:Series) *
        ((PowerSeries.derivative ℚ)^[i.val]) (PowerSeries.mk u)) =
        PowerSeries.mk (eulerRow Q u) := by
  choose A hA using fun i : Fin (μ+1) ↦ encoded_term μ i.val (by omega) (P i)
  let T := ∑ i, A i
  refine ⟨T.natDegree, fun i ↦ T.coeff i.val, fun u ↦ ?_⟩
  ext n
  rw [PowerSeries.coeff_mk, mul_sum, map_sum]
  simp_rw [hA]
  have he : ∑ i, encodedRow (A i) u n = encodedRow T u n := by
    unfold encodedRow
    rw [sum_comm]
    simp [T, finsetSum_coeff, eval_finsetSum, sum_mul]
  rw [he, encodedRow, eulerRow]
  let g := fun i ↦ if i ≤ n then (T.coeff i).eval (n:ℚ) * u (n-i) else 0
  calc
    _ = ∑ i ∈ range (n+1), g i := by
      refine sum_congr rfl fun i hi ↦ ?_
      exact (if_pos (mem_range_succ_iff.mp hi)).symm
    _ = ∑ i ∈ range (T.natDegree+1), g i := by
      by_cases h : n ≤ T.natDegree
      · exact sum_subset (range_mono (by omega)) (fun i _ hi ↦ by
          simp [g, show ¬i ≤ n by simp at hi; omega])
      · symm
        exact sum_subset (range_mono (by omega)) (fun i _ hi ↦ by
          simp [g, coeff_eq_zero_of_natDegree_lt (show T.natDegree < i by simp at hi; omega)])
    _ = _ := (Fin.sum_univ_eq_sum_range g _).symm

private theorem polynomial_series_iff {m : ℕ} (P : Fin (m+1) → ℚ[X]) (u : ℕ → ℚ) :
    (∃ q : ℚ[X], PowerSeries.mk (eulerRow P u) = (q : Series)) ↔ CommonBasis.SolvesBackward P u := by
  have hrow (n : ℕ) (hn : m ≤ n) :
      eulerRow P u n = ∑ i, (P i).eval (n:ℚ) * u (n-i.val) := by
    exact sum_congr rfl fun i _ ↦ if_pos (by omega)
  constructor
  · rintro ⟨q,hq⟩
    filter_upwards [eventually_ge_atTop m, eventually_gt_atTop q.natDegree] with n hn hdeg
    rw [← hrow n hn, ← PowerSeries.coeff_mk n (eulerRow P u), hq, Polynomial.coeff_coe,
      coeff_eq_zero_of_natDegree_lt hdeg]
  · intro h
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    refine ⟨PowerSeries.trunc (N+m) (PowerSeries.mk (eulerRow P u)), ?_⟩
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hn
    · rfl
    · rw [PowerSeries.coeff_mk,hrow n (by omega),hN n (by omega)]

private theorem clear_rows {μ : ℕ} (R : Fin (μ+1) → K) (B : ℚ[X]) :
    ∃ D : ℚ[X], D ≠ 0 ∧ ∃ m, ∃ Q : Fin (m+1) → ℚ[X], ∀ u : ℕ → ℚ,
      (HahnSeries.ofPowerSeries ℤ ℚ) (PowerSeries.mk (eulerRow Q u)) =
      algebraMap K E (algebraMap ℚ[X] K (D * B)) * operatorValue R (PowerSeries.mk u) := by
  obtain ⟨D,P,hD,hP,_⟩ := exists_polynomial_operator R
  obtain ⟨m,Q,hQ⟩ := encode_polynomial (fun i ↦ B * P i)
  refine ⟨X^μ * D,mul_ne_zero (pow_ne_zero _ X_ne_zero) hD,m,Q,fun u ↦ ?_⟩
  let φ := algebraMap ℚ[X] K
  let ψ := algebraMap K E
  have hp (q : ℚ[X]) : (HahnSeries.ofPowerSeries ℤ ℚ) (q : Series) =
      ψ (φ q) := RatFunc.coe_coe q
  rw [← hQ, ← Polynomial.coe_X, ← Polynomial.coe_pow, map_mul, hp, map_sum]
  simp only [operatorValue, map_mul, hp, hP, φ, ψ]
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  change _ * ((_ * (_ * algebraMap K E (R i))) * _) =
    _ * (algebraMap K E (R i) * _)
  ring

private theorem kill_rows {m : ℕ} (P : Fin (m+1) → ℚ[X]) (u : ℕ → ℚ) :
    (HahnSeries.ofPowerSeries ℤ ℚ) (PowerSeries.mk (eulerRow P u)) = 0 ↔ EulerEquation P u := by
  rw [map_eq_zero_iff _ (HahnSeries.ofPowerSeries_injective (Γ := ℤ))]
  constructor
  · intro h n
    change eulerRow P u n = 0
    rw [← PowerSeries.coeff_mk n (eulerRow P u), h, map_zero]
  · intro h
    ext n
    rw [PowerSeries.coeff_mk, map_zero]
    exact h n

/-- Transfer of a homogeneous equation to an inhomogeneous equation from
the inclusion of all backward recurrences. No hypothesis on initial rows
of the target is required. -/
theorem RationalOperatorAnnihilates.rationalOutput_of_tail {μ : ℕ}
    {R : Fin (μ+1) → RatFunc ℚ} {f u : ℕ → ℚ}
    (h : RationalOperatorAnnihilates R (PowerSeries.mk f))
    (ht : ∀ {m} (P : Fin (m+1) → ℚ[X]), CommonBasis.SolvesBackward P f → CommonBasis.SolvesBackward P u) :
    RationalOutput R (PowerSeries.mk u) := by
  let φ := algebraMap ℚ[X] K
  let ψ := algebraMap K E
  obtain ⟨D,hD,m,Q,hQ⟩ := clear_rows R 1
  simp only [mul_one] at hQ
  have he : EulerEquation Q f := (kill_rows Q f).mp (by
    rw [hQ, show operatorValue R (PowerSeries.mk f) = 0 from h, mul_zero])
  have hf : CommonBasis.SolvesBackward Q f := by
    filter_upwards [eventually_ge_atTop m] with n hn
    have hi (i : Fin (m+1)) : i.val ≤ n := by omega
    simpa only [if_pos (hi _)] using he n
  obtain ⟨q,hq⟩ := (polynomial_series_iff Q u).mpr (ht Q hf)
  have hz := hQ u
  rw [hq, show HahnSeries.ofPowerSeries ℤ ℚ (q : Series) = ψ (φ q) from RatFunc.coe_coe q] at hz
  have hφ : φ D ≠ 0 := (map_ne_zero_iff φ (RatFunc.algebraMap_injective ℚ)).mpr hD
  refine ⟨φ q / φ D, ?_⟩
  change _ = ψ (φ q / φ D)
  rw [map_div₀, eq_div_iff ((map_ne_zero_iff ψ ψ.injective).mpr hφ), mul_comm]
  exact hz.symm

/-- If every eventual equation of the target seed is valid from row zero,
a rational output transfers to a homogeneous equation on the seed. -/
theorem RationalOutput.annihilates_of_tail {μ : ℕ}
    {R : Fin (μ+1) → RatFunc ℚ} {f u : ℕ → ℚ}
    (h : RationalOutput R (PowerSeries.mk u))
    (ht : ∀ {m} (P : Fin (m+1) → ℚ[X]), CommonBasis.SolvesBackward P u → EulerEquation P f) :
    RationalOperatorAnnihilates R (PowerSeries.mk f) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨D,hD,m,Q,hQ⟩ := clear_rows R z.denom
  let φ := algebraMap ℚ[X] K
  let ψ := algebraMap K E
  have hφ : φ z.denom ≠ 0 :=
    (map_ne_zero_iff φ (RatFunc.algebraMap_injective ℚ)).mpr z.denom_ne_zero
  have hu : CommonBasis.SolvesBackward Q u := by
    apply (polynomial_series_iff Q u).mp
    refine ⟨D*z.num, HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_⟩
    rw [hQ, hz, show HahnSeries.ofPowerSeries ℤ ℚ ((D*z.num : ℚ[X]) : Series) =
      ψ (φ (D*z.num)) from RatFunc.coe_coe (D*z.num)]
    change ψ (φ (D * z.denom)) * ψ z = ψ (φ (D * z.num))
    rw [← map_mul, map_mul φ, map_mul φ, mul_assoc,
      mul_comm (φ z.denom), (eq_div_iff hφ).mp z.num_div_denom.symm]
  have he := (kill_rows Q f).mpr (ht Q hu)
  rw [hQ] at he
  exact (mul_eq_zero.mp he).resolve_left ((map_ne_zero_iff ψ ψ.injective).mpr
    ((map_ne_zero_iff φ (RatFunc.algebraMap_injective ℚ)).mpr
      (mul_ne_zero hD z.denom_ne_zero)))

end
end BinomialPowerSums.DifferentialBound

/-! ## Rational outputs and the homogeneous seed

For either family, a rational differential operator takes a nonzero solution
germ to a rational function exactly when it kills the seed. The argument uses
the equality of recurrence ideals and the arithmetic recovery of the boundary
rows. It does not require irreducibility of the seed differential operator.
-/

namespace BinomialPowerSums.DifferentialBound

open Filter Finset Polynomial FactorCriterion MinimalAnnihilator OreProduct CommonBasis
open DifferentialEquation

/-- Equality of the inhomogeneous and homogeneous ideals on the indicated
series. We quantify over all finite coefficient vectors, including zero. -/
def RationalOutputTransfer (f g : Series) : Prop :=
  ∀ (k : ℕ) (R : Fin (k+1) → RatFunc ℚ), RationalOutput R g ↔ RationalOperatorAnnihilates R f

private theorem to_shift {m : ℕ} (P : Fin (m+1) → ℚ[X]) :
    ∃ T : Fin (m+1) → RatFunc ℂ, ∀ u : ℕ → ℚ,
      SolvesBackward P u ↔ Ann T (fun n ↦ (u n:ℂ)) := by
  let ι := Rat.castHom ℂ
  let Q (i : ℕ) := if h : i < m+1 then (P ⟨i,h⟩).map ι else 0
  refine ⟨ofPolynomial m (forward m Q),fun u ↦ ?_⟩
  rw [ann_ofPolynomial_iff, ← backward_iff_forward]
  have he (n : ℕ) :
      backwardAction m Q (fun k ↦ (u k:ℂ)) n =
        ι (∑ i, (P i).eval (n:ℚ) * u (n-i.val)) := by
    rw [backwardAction, ← Fin.sum_univ_eq_sum_range, map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show Q i.val = (P i).map ι from dif_pos i.isLt, map_mul]
    have h := eval_map_apply (f := ι) (p := P i) (n:ℚ)
    rw [map_natCast] at h
    exact congrArg (· * (u (n-i.val):ℂ)) h
  simp only [SolvesBackward, he, map_eq_zero_iff ι ι.injective]

private theorem nonzero_germ (u : ℕ → ℚ) (hn : ¬∀ᶠ n in atTop, u n = 0) :
    ((fun n ↦ (u n:ℂ)) : Germ (atTop : Filter ℕ) ℂ) ≠ 0 := by
  intro h
  apply hn
  have he : (fun n ↦ (u n:ℂ)) =ᶠ[atTop] fun _ ↦ (0:ℂ) := Germ.coe_eq.mp h
  filter_upwards [he] with n hh
  exact_mod_cast hh

private theorem transfer_of_common (f u : ℕ → ℚ)
    (hc : ∀ {m : ℕ} (T : Fin (m+1) → RatFunc ℂ),
      Ann T (fun n ↦ (u n:ℂ)) ↔ Ann T (fun n ↦ (f n:ℂ)))
    (he : ∀ {m : ℕ} (P : Fin (m+1) → ℚ[X]), SolvesBackward P f → EulerEquation P f) :
    RationalOutputTransfer (PowerSeries.mk f) (PowerSeries.mk u) := by
  have ht {m : ℕ} (P : Fin (m+1) → ℚ[X]) : SolvesBackward P u ↔ SolvesBackward P f := by
    obtain ⟨T,hT⟩ := to_shift P
    rw [hT, hT, hc]
  exact fun _ R ↦ ⟨fun h ↦ h.annihilates_of_tail fun P hp ↦ he P ((ht P).mp hp),
    fun h ↦ h.rationalOutput_of_tail fun P ↦ (ht P).mpr⟩

/-- Proposition 11.1, ordinary family. Every rational representative, with
arbitrary finite initial changes, has the same rational-output ideal. -/
theorem ordinary_rationalOutput_transfer {r d : ℕ} (hr : 2 ≤ r)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (ordinary r n:ℂ)) d)
    (hf : Ann Q (fun n ↦ (ordinary r n:ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n:ℂ))) (hn : ¬∀ᶠ n in atTop, u n = 0) :
    RationalOutputTransfer (PowerSeries.mk fun n ↦ (ordinary r n:ℚ)) (PowerSeries.mk u) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨M,hM,h⟩ := MinimalSolutionTransfer.clear_operator Q
  refine transfer_of_common _ _ ?_ (fun _ ↦ ordinary_eulerEquation_of_tail hr)
  intro m T
  simpa only [Rat.cast_natCast] using MinimalSolutionTransfer.ordinary_ann_iff M
    ((hM (Fin.last d)).mpr hl) hm ((h _).mpr hf) ((h _).mpr hu) (nonzero_germ u hn) T

/-- Proposition 11.1, normalized alternating family. -/
theorem alternating_rationalOutput_transfer {r d : ℕ} (hr : 2 ≤ r)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating r n:ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating r n:ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n:ℂ))) (hn : ¬∀ᶠ n in atTop, u n = 0) :
    RationalOutputTransfer (PowerSeries.mk fun n ↦ (alternating r n:ℚ)) (PowerSeries.mk u) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨M,hM,h⟩ := MinimalSolutionTransfer.clear_operator Q
  refine transfer_of_common _ _ ?_ (fun _ ↦ alternating_eulerEquation_of_tail hr)
  intro m T
  simpa only [Rat.cast_intCast] using MinimalSolutionTransfer.alternating_ann_iff (s := s)
    (by omega) M ((hM (Fin.last d)).mpr hl) hm ((h _).mpr hf) ((h _).mpr hu)
    (nonzero_germ u hn) T

end BinomialPowerSums.DifferentialBound

/-! ## The inhomogeneous ideal and the extra first-order factor

Let `L` be the monic least differential operator of a seed `f`. For every
rational representative `g` of a nonzero solution germ we prove that the
operators sending `g` to a rational function are precisely the left multiples
of `L`. Write `z = Lg`. If `z = 0` the same monic operator is minimal for `g`.
If `z ≠ 0` the monic minimal operator is `(∂ - z'/z) L`, of order one higher.

The decision whether `z` vanishes in terms of the companion index is a
separate question. No classification of homogeneous companions is assumed.
-/

namespace BinomialPowerSums.DifferentialBound

open DifferentialEquation FactorCriterion Filter HarmonicPeriods RelativePeriodAlgebra
open CentralBinomialGeometry
open scoped LaurentSeries RatFunc HahnSeries PowerSeries

noncomputable section

attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter


/-- The normal-form coefficients of `(∂ - z'/z)L`, by the Leibniz rule.
The application to an inhomogeneous equation requires `z ≠ 0`. -/
def logarithmicLift {μ : ℕ} (L : Fin (μ+1) → RatFunc ℚ) (z : RatFunc ℚ) :
    Fin (μ+1+1) → RatFunc ℚ :=
  Fin.snoc (α := fun _ ↦ RatFunc ℚ)
    (fun i ↦ rationalParameter.deriv (L i) - (rationalParameter.deriv z / z) * L i) 0 +
    Fin.cons (α := fun _ ↦ RatFunc ℚ) 0 L

@[simp] theorem logarithmicLift_last {μ : ℕ} (L : Fin (μ+1) → K) (z : K) :
    logarithmicLift L z (Fin.last (μ+1)) = L (Fin.last μ) := by
  rw [logarithmicLift, Pi.add_apply, Fin.snoc_last, zero_add, ← Fin.succ_last, Fin.cons_succ]

/-- The coefficient vector agrees with multiplication in the differential Ore algebra. -/
theorem logarithmicLift_product {μ : ℕ} (L : Fin (μ+1) → K) (z : K) :
    differentialCoefficients (logarithmicLift L z) =
      differentialRightProduct (differentialCoefficients L)
        (Finsupp.single 1 1 - Finsupp.single 0 (rationalParameter.deriv z / z)) := by
  let c := rationalParameter.deriv z / z
  let a : Fin (μ+1+1) → K :=
    Fin.snoc (α := fun _ ↦ K) (fun i ↦ rationalParameter.deriv (L i) - c * L i) 0
  let b : Fin (μ+1+1) → K := Fin.cons (α := fun _ ↦ K) 0 L
  have ha : differentialCoefficients a =
      ∑ i : Fin (μ+1), Finsupp.single i.val (rationalParameter.deriv (L i) - c * L i) := by
    rw [differentialCoefficients, Fin.sum_univ_castSucc]
    simp [a]
  have hb : differentialCoefficients b = ∑ i : Fin (μ+1), Finsupp.single (i.val+1) (L i) := by
    rw [differentialCoefficients, Fin.sum_univ_succ]
    simp [b]
  have hab : differentialCoefficients (logarithmicLift L z) =
      differentialCoefficients a + differentialCoefficients b := by
    change differentialCoefficients (a+b) = _
    simp [differentialCoefficients, Finsupp.single_add, Finset.sum_add_distrib]
  rw [hab, ha, hb]
  simp only [differentialRightProduct, map_sub, Finsupp.linearCombination_single, one_smul,
    Function.iterate_one, Function.iterate_zero_apply, differentialCoefficients, map_sum,
    Finset.smul_sum, operatorConnection, Finsupp.liftAddHom_apply_single,
    AddMonoidHom.add_apply, AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply,
    Finsupp.single_sub, Finsupp.smul_single, smul_eq_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, c]
  exact sub_add_eq_add_sub _ _ _

private theorem map_vector {μ : ℕ} (L : Fin (μ+1) → K) (g : Series) :
    formalJetMap g (differentialCoefficients L) = operatorValue L g := by
  change _ = ∑ i, L i • laurentJet g i.val
  simp [formalJetMap, differentialCoefficients, laurentJet]

/-- Applying the logarithmic derivative of the nonzero rational right hand
side produces a homogeneous equation for the same representative. -/
theorem logarithmicLift_annihilates {μ : ℕ} {L : Fin (μ+1) → K} {g : Series}
    {z : K} (hz : operatorValue L g = (z : E)) (hne : z ≠ 0) :
    RationalOperatorAnnihilates (logarithmicLift L z) g := by
  change operatorValue (logarithmicLift L z) g = 0
  rw [← map_vector, logarithmicLift_product, formalJetMap_differentialRightProduct, map_vector, hz]
  simp only [map_sub, Finsupp.linearCombination_single, one_smul, Function.iterate_one,
    Function.iterate_zero_apply]
  change expansionDerivative (algebraMap K E z) - (baseDerivative z / z) •
    algebraMap K E z = 0
  rw [expansionDerivative_rational, Algebra.smul_def, ← map_mul, div_mul_cancel₀ _ hne, sub_self]

/-- A homogeneous equation on the representative always annihilates the seed. -/
theorem RationalOutputTransfer.annihilates {f g : Series} (h : RationalOutputTransfer f g)
    {k : ℕ} {P : Fin (k+1) → K} (hP : RationalOperatorAnnihilates P g) :
    RationalOperatorAnnihilates P f :=
  (h _ P).mp ⟨0, by rw [show operatorValue P g = 0 from hP]; exact (map_zero _).symm⟩

/-- Irrationality of the representative follows already from the order-zero
case of the transfer, without determining the differential order of the seed. -/
theorem RationalOutputTransfer.not_rational {f g : Series} (h : RationalOutputTransfer f g)
    (hf : f ≠ 0) : ¬∃ z : RatFunc ℚ, (g : LaurentSeries ℚ) = (z : LaurentSeries ℚ) := by
  let P : Fin (0+1) → K := fun _ ↦ 1
  have he (u : Series) : operatorValue P u = (u : E) := by
    rw [operatorValue, Fin.sum_univ_one]
    change algebraMap K E 1 * (u : E) = (u : E)
    rw [map_one,one_mul]
  rintro ⟨z,hz⟩
  have ha : operatorValue P f = 0 := (h _ P).mp ⟨z,(he g).trans hz⟩
  rw [he] at ha
  exact hf (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (ha.trans (map_zero _).symm))

/-- The least differential order cannot decrease on passing from the seed
to a nonzero rational solution, regardless of the initial coefficients. -/
theorem RationalOutputTransfer.order_le {f g : Series} (h : RationalOutputTransfer f g)
    {μ k : ℕ} (hμ : IsLeast {n | HasRationalOrderAtMost n f} μ)
    (hk : HasRationalOrderAtMost k g) : μ ≤ k := by
  obtain ⟨P,hP,hg⟩ := hk
  exact hμ.2 ⟨P,hP,h.annihilates (P := P) hg⟩

/-- Proposition 11.1 over the rational function field, with the cases
distinguished by the actual right hand side `z`. -/
structure InhomogeneousFormula (f g : Series) (μ : ℕ) (L : Fin (μ+1) → RatFunc ℚ)
    (z : RatFunc ℚ) : Prop where
  seedOrder : IsLeast {n | HasRationalOrderAtMost n f} μ
  seedMonic : L (Fin.last μ) = 1
  seedEquation : RationalOperatorAnnihilates L f
  residual : operatorValue L g = (z : LaurentSeries ℚ)
  principal : ∀ (k : ℕ) (P : Fin (k+1) → RatFunc ℚ), RationalOutput P g ↔
    ∃ C, differentialRightProduct (differentialCoefficients L) C = differentialCoefficients P
  homogeneous : z = 0 → IsLeast {n | HasRationalOrderAtMost n g} μ ∧
    RationalOperatorAnnihilates L g
  inhomogeneous : z ≠ 0 → IsLeast {n | HasRationalOrderAtMost n g} (μ+1) ∧
    logarithmicLift L z (Fin.last (μ+1)) = 1 ∧ RationalOperatorAnnihilates (logarithmicLift L z) g

theorem RationalOutputTransfer.formula {f g : Series} (h : RationalOutputTransfer f g)
    (hf : DFinite f) : ∃ μ L z, InhomogeneousFormula f g μ L z := by
  obtain ⟨μ,hμ,L,hm,hL,hdiv⟩ := exists_monic_principal_differential_annihilator f hf
  obtain ⟨z,hz⟩ := (h _ L).mpr hL
  refine ⟨μ,L,z,hμ,hm,hL,hz,fun k P ↦ (h _ P).trans (hdiv k P),?_,?_⟩
  · intro hzero
    have ha : RationalOperatorAnnihilates L g := by
      change operatorValue L g = 0
      rw [hz,hzero]
      exact map_zero _
    exact ⟨⟨⟨L,⟨Fin.last μ, hm ▸ one_ne_zero⟩,ha⟩,fun _ hk ↦ h.order_le hμ hk⟩,ha⟩
  · intro hn
    have htop : logarithmicLift L z (Fin.last (μ+1)) = 1 :=
      (logarithmicLift_last L z).trans hm
    have ha := logarithmicLift_annihilates hz hn
    refine ⟨⟨⟨logarithmicLift L z,⟨Fin.last _, htop ▸ one_ne_zero⟩,ha⟩,?_⟩,htop,ha⟩
    intro k hk
    have hb := h.order_le hμ hk
    rcases hb.eq_or_lt with hEq | hlt
    · subst k
      have hg : IsLeast {n | HasRationalOrderAtMost n g} μ :=
        ⟨hk,fun _ he ↦ h.order_le hμ he⟩
      obtain ⟨P,⟨hp,hPg⟩,_⟩ := existsUnique_monic_of_least hg
      have he := (existsUnique_monic_of_least hμ).unique
        (y₁ := P) (y₂ := L) ⟨hp,h.annihilates hPg⟩ ⟨hm,hL⟩
      rw [he] at hPg
      have hz' : algebraMap K E z = 0 := hz.symm.trans hPg
      exact False.elim (hn ((map_eq_zero_iff _ (algebraMap K E).injective).mp hz'))
    · exact hlt

/-- The ordinary binomial sums, including every nonzero rational solution
germ and every choice of rational initial values. -/
theorem ordinary_inhomogeneous_formula {r d : ℕ} (hr : 2 ≤ r)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (ordinary r n:ℂ)) d)
    (hf : Ann Q (fun n ↦ (ordinary r n:ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n:ℂ))) (hn : ¬∀ᶠ n in atTop, u n = 0) :
    ∃ μ L z, InhomogeneousFormula (PowerSeries.mk fun n ↦ (ordinary r n:ℚ))
      (PowerSeries.mk u) μ L z := by
  apply RationalOutputTransfer.formula (ordinary_rationalOutput_transfer hr Q hl hm hf u hu hn)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨P,hP,h,_⟩ := CompanionSolutionSpaces.ordinary_common_basis s
  exact dFinite_of_recurrence P hP _ (by
    simpa [CommonBasis.SolvesBackward] using h (⟨0,by omega⟩ : Fin (((s+1)+1)/2)))

/-- The normalized alternating family, for all exponents at least two. -/
theorem alternating_inhomogeneous_formula {r d : ℕ} (hr : 2 ≤ r)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating r n:ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating r n:ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n:ℂ))) (hn : ¬∀ᶠ n in atTop, u n = 0) :
    ∃ μ L z, InhomogeneousFormula (PowerSeries.mk fun n ↦ (alternating r n:ℚ))
      (PowerSeries.mk u) μ L z := by
  apply RationalOutputTransfer.formula (alternating_rationalOutput_transfer hr Q hl hm hf u hu hn)
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨P,hP,h,_⟩ := CompanionSolutionSpaces.alternating_common_basis s
  exact dFinite_of_recurrence P hP _ (by
    simpa [CommonBasis.SolvesBackward] using h (⟨0,by omega⟩ : Fin ((s+1)/2)))

end
end BinomialPowerSums.DifferentialBound
