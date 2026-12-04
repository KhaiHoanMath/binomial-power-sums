import BinomialPowerSums.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Formal binomial deformations

We work with formal power series, so coefficient extraction and rescaling do
not require a convergence argument. The parameters of the two finite products
are kept general until the specialization to the reciprocals (1/h).

The main arithmetic statement in this file is `scaled_coefficient_integral`.
A common multiple of the row indices clears the denominators in every
coefficient, in both the ordinary and alternating rows.
-/

namespace BinomialPowerSums.Companions

open Finset PowerSeries

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The geometric series with coefficient `a ^ d` in degree `d`. -/
def geometric (a : R) : PowerSeries R := PowerSeries.mk fun d => a ^ d

@[simp] theorem coeff_geometric (a : R) (d : ℕ) :
    PowerSeries.coeff d (geometric a) = a ^ d := by simp [geometric]

@[simp] theorem constantCoeff_geometric (a : R) :
    PowerSeries.constantCoeff (geometric a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp

theorem rescale_geometric (q a : R) :
    PowerSeries.rescale q (geometric a) = geometric (q * a) := by
  ext d
  simp [PowerSeries.coeff_rescale, mul_pow]

theorem map_geometric (f : R →+* S) (a : R) :
    PowerSeries.map f (geometric a) = geometric (f a) := by
  ext d
  simp

/-- The formal inverse identity underlying the definition of the deformation. -/
theorem geometric_mul_one_sub (a : R) :
    geometric a * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  have h := congrArg (PowerSeries.rescale a) (PowerSeries.mk_one_mul_one_sub_eq_one R)
  have hg : PowerSeries.rescale a (PowerSeries.mk (1 : ℕ → R)) = geometric a := by
    ext d
    simp [PowerSeries.coeff_rescale, geometric]
  simpa only [map_mul, map_sub, map_one, PowerSeries.rescale_X, hg] using h

/-- Product of the inverse factors with the first `k` weights. -/
def side (w : ℕ → R) (k : ℕ) : PowerSeries R :=
  ∏ h ∈ range k, geometric (w h)

/-- The finite binomial deformation. Use `e = 1` for an ordinary row and
`e = -1` for a signed row. The outer sign of the alternating family is added
in `alternatingSeries`. The index `h` of a weight starts at zero. -/
def row (e : ℤ) (r N : ℕ) (w : ℕ → R) : PowerSeries R :=
  ∑ k ∈ range (N + 1),
    ((e ^ k * (N.choose k : ℤ) ^ r : ℤ) : PowerSeries R) *
      (side w k * side (fun h => -w h) (N - k)) ^ r

theorem rescale_row (e : ℤ) (r N : ℕ) (w : ℕ → R) (q : R) :
    PowerSeries.rescale q (row e r N w) = row e r N (fun h => q * w h) := by
  simp [row, side, rescale_geometric, mul_neg]

theorem map_row (f : R →+* S) (e : ℤ) (r N : ℕ) (w : ℕ → R) :
    PowerSeries.map f (row e r N w) = row e r N (fun h => f (w h)) := by
  simp [row, side, map_geometric]

/-- The row uses only the weights with indices strictly below `N`. -/
theorem row_congr_weights (e : ℤ) (r N : ℕ) (u v : ℕ → R)
    (h : ∀ i < N, u i = v i) : row e r N u = row e r N v := by
  unfold row
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have h₁ : side u k = side v k := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [h i (by have := Finset.mem_range.mp hi; omega)]
  have h₂ : side (fun i => -u i) (N-k) = side (fun i => -v i) (N-k) := by
    apply Finset.prod_congr rfl
    intro i hi
    change geometric (-u i) = geometric (-v i)
    rw [h i (by have := Finset.mem_range.mp hi; omega)]
  rw [h₁, h₂]

/-- The undeformed row is the constant coefficient. -/
theorem constantCoeff_row (e : ℤ) (r N : ℕ) (w : ℕ → R) :
    PowerSeries.constantCoeff (row e r N w) =
      ((∑ k ∈ range (N+1), e ^ k * (N.choose k : ℤ) ^ r : ℤ) : R) := by
  simp [row, side]

/-- The weights of the deformation in the manuscript. -/
def reciprocalWeight (i : ℕ) : ℚ := ((i+1 : ℕ) : ℚ)⁻¹

/-- The ordinary generating series in the deformation variable. -/
def ordinarySeries (r n : ℕ) : PowerSeries ℚ := row 1 r n reciprocalWeight

/-- The alternating generating series, including the factor `(-1)^n`. -/
def alternatingSeries (r n : ℕ) : PowerSeries ℚ :=
  (-1)^n * row (-1) r (2*n) reciprocalWeight

/-- The ordinary companion value at row `n`. -/
def ordinaryCompanion (r j n : ℕ) : ℚ :=
  PowerSeries.coeff (2*j) (ordinarySeries r n)

/-- The alternating companion value at row `n`. -/
def alternatingCompanion (r j n : ℕ) : ℚ :=
  PowerSeries.coeff (2*j) (alternatingSeries r n)

/-- The zeroth ordinary companion recovers the original binomial sum. -/
@[simp] theorem ordinaryCompanion_zero (r n : ℕ) :
    ordinaryCompanion r 0 n = (ordinary r n : ℚ) := by
  simp [ordinaryCompanion, ordinarySeries, ordinary, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_row]

/-- The zeroth alternating companion recovers the normalized signed sum. -/
@[simp] theorem alternatingCompanion_zero (r n : ℕ) :
    alternatingCompanion r 0 n = (alternating r n : ℚ) := by
  simp [alternatingCompanion, alternatingSeries, alternating,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_row]

/-- Reflecting the index `k ↦ N-k` exchanges the two products. A sign
`e` with square one therefore contributes the single factor `e^N`. -/
theorem row_reflection (e : ℤ) (he : e ^ 2 = 1) (r N : ℕ) (w : ℕ → R) :
    PowerSeries.rescale (-1 : R) (row e r N w) =
      ((e ^ N : ℤ) : PowerSeries R) * row e r N w := by
  rw [rescale_row]
  simp only [neg_one_mul]
  unfold row
  rw [Finset.mul_sum]
  apply Finset.sum_bij' (fun k _ => N-k) (fun k _ => N-k)
  · intro k hk
    simp only [Finset.mem_range] at *
    omega
  · intro k hk
    simp only [Finset.mem_range] at *
    omega
  · intro k hk
    have := Finset.mem_range.mp hk
    omega
  · intro k hk
    have := Finset.mem_range.mp hk
    omega
  · intro k hk
    have hkn : k ≤ N := by have := Finset.mem_range.mp hk; omega
    have hsquare : e ^ (N-k) * e ^ (N-k) = 1 := by
      rw [← mul_pow, ← sq, he, one_pow]
    have hs : e ^ k = e ^ N * e ^ (N-k) := by
      calc
        e ^ k = e ^ k * (e ^ (N-k) * e ^ (N-k)) := by rw [hsquare, mul_one]
        _ = e ^ N * e ^ (N-k) := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hkn]
    have hcast := congrArg (fun z : ℤ => (z : PowerSeries R)) hs
    push_cast at hcast
    rw [Nat.choose_symm hkn, Nat.sub_sub_self hkn]
    simp only [neg_neg, Int.cast_mul, Int.cast_pow]
    rw [hcast]
    ring

/-- Every ordinary row is even in the deformation variable. -/
theorem ordinarySeries_even (r n : ℕ) :
    PowerSeries.rescale (-1 : ℚ) (ordinarySeries r n) = ordinarySeries r n := by
  simpa [ordinarySeries] using (row_reflection 1 (by norm_num) r n reciprocalWeight)

/-- After normalization, every alternating row is also even. -/
theorem alternatingSeries_even (r n : ℕ) :
    PowerSeries.rescale (-1 : ℚ) (alternatingSeries r n) = alternatingSeries r n := by
  have h := row_reflection (-1) (by norm_num) r (2*n) reciprocalWeight
  have hsign : (-1 : ℤ) ^ (2*n) = 1 := by rw [pow_mul]; norm_num
  simp only [hsign, Int.cast_one, one_mul] at h
  simp [alternatingSeries, h]

/-- In characteristic zero, substitution invariance under `t ↦ -t`
forces all odd coefficients to vanish. -/
theorem odd_coeff_eq_zero (f : PowerSeries ℚ)
    (h : PowerSeries.rescale (-1 : ℚ) f = f) (j : ℕ) :
    PowerSeries.coeff (2*j+1) f = 0 := by
  have hh := congrArg (PowerSeries.coeff (2*j+1)) h
  rw [PowerSeries.coeff_rescale, pow_succ, pow_mul] at hh
  norm_num at hh
  linarith

/-- The least common multiple of the positive row indices, equal to one
for the empty row. -/
abbrev rowLCM := Nat.lcmUpto

theorem succ_dvd_rowLCM {i N : ℕ} (h : i < N) : i+1 ∣ rowLCM N :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩ : i+1 ∈ Icc 1 N)

/-- Substituting `q*t` produces an integer power series as soon as every
positive index through `N` divides `q`. The proof gives the integer series
explicitly using the weights `q/(i+1)`. -/
theorem rescale_row_eq_integer (e : ℤ) (r N q : ℕ)
    (hq : ∀ i < N, i+1 ∣ q) :
    PowerSeries.rescale (q : ℚ) (row e r N reciprocalWeight) =
      PowerSeries.map (Int.castRingHom ℚ) (row e r N (fun i => ((q / (i+1) : ℕ) : ℤ))) := by
  rw [rescale_row, map_row]
  apply row_congr_weights
  intro i hi
  change (q : ℚ) * (((i+1 : ℕ) : ℚ))⁻¹ = (((q/(i+1) : ℕ) : ℤ) : ℚ)
  rw [Int.cast_natCast, Nat.cast_div (hq i hi) (by positivity)]
  rfl

/-- Every coefficient of the rescaled row is integral. -/
theorem scaled_row_integral (e : ℤ) (r N q : ℕ) (hq : ∀ i < N, i+1 ∣ q) :
    ∃ g : PowerSeries ℤ, PowerSeries.rescale (q : ℚ) (row e r N reciprocalWeight) =
      PowerSeries.map (Int.castRingHom ℚ) g :=
  ⟨_, rescale_row_eq_integer e r N q hq⟩

/-- Coefficient form of `scaled_row_integral`, in every degree. -/
theorem scaled_coefficient_integral (e : ℤ) (r N d : ℕ) :
    ∃ z : ℤ, (rowLCM N : ℚ)^d * PowerSeries.coeff d (row e r N reciprocalWeight) = z := by
  obtain ⟨g, hg⟩ := scaled_row_integral e r N (rowLCM N)
    (fun _ hi => succ_dvd_rowLCM hi)
  refine ⟨PowerSeries.coeff d g, ?_⟩
  simpa [PowerSeries.coeff_rescale] using congrArg (PowerSeries.coeff d) hg

/-- The ordinary integral-scaling bound, `ℓ_n^(2j) A_{r,j}(n) ∈ ℤ`. -/
theorem ordinaryCompanion_integral (r j n : ℕ) :
    ∃ z : ℤ, (rowLCM n : ℚ)^(2*j) * ordinaryCompanion r j n = z :=
  scaled_coefficient_integral 1 r n (2*j)

/-- The alternating integral-scaling bound, `ℓ_{2n}^(2j) B_{r,j}(n) ∈ ℤ`. -/
theorem alternatingCompanion_integral (r j n : ℕ) :
    ∃ z : ℤ, (rowLCM (2*n) : ℚ)^(2*j) * alternatingCompanion r j n = z := by
  obtain ⟨g, hg⟩ := scaled_row_integral (-1) r (2*n) (rowLCM (2*n))
    (fun _ hi => succ_dvd_rowLCM hi)
  have h : PowerSeries.rescale (rowLCM (2*n) : ℚ) (alternatingSeries r n) =
      PowerSeries.map (Int.castRingHom ℚ) ((-1)^n * g) := by
    simp [alternatingSeries, hg]
  refine ⟨PowerSeries.coeff (2*j) ((-1)^n * g), ?_⟩
  simpa only [alternatingCompanion, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
    Int.coe_castRingHom] using congrArg (PowerSeries.coeff (2*j)) h

end

end BinomialPowerSums.Companions
