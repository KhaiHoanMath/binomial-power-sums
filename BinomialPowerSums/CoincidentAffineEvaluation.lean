import BinomialPowerSums.CoincidentHarmonicAnalytic
import BinomialPowerSums.CoincidentAffineFamily

/-! # Evaluating affine harmonic relations throughout the positive disk

Multiplying by all participating seed denominators reduces a formal
relation to convergent series. This gives an identity at every positive
interior point, without convergence assumptions on the formal inverses.
-/
namespace BinomialPowerSums.Coincident.HarmonicRank
open Filter Topology Finset PowerSeries RealEvaluation HarmonicDigits
open scoped PowerSeries
noncomputable section

def affineValue (r R : ℕ) (x : ℝ) : ℝ :=
  harmonicValue r R x-((r:ℝ)-3)*harmonicValue 4 R x+
    ((r:ℝ)-4)*harmonicValue 3 R x

def affineDenominator (r : ℕ) : ℚ⟦X⟧ := seed r*seed 4*seed 3

def affineNumerator (r : ℕ) : ℚ⟦X⟧ :=
  HarmonicDigits.harmonic r*seed 4*seed 3-
    ((r:ℚ)-3) • (HarmonicDigits.harmonic 4*seed r*seed 3)+
    ((r:ℚ)-4) • (HarmonicDigits.harmonic 3*seed r*seed 4)

theorem affine_numerator_identity (r : ℕ) :
    affineDenominator r*affineHarmonic r=affineNumerator r := by
  calc
    affineDenominator r*affineHarmonic r =
        (seed r*normalized r)*seed 4*seed 3-
        C ((r:ℚ)-3)*((seed 4*normalized 4)*seed r*seed 3)+
        C ((r:ℚ)-4)*((seed 3*normalized 3)*seed r*seed 4) := by
      unfold affineDenominator affineHarmonic
      ring
    _ = _ := by
      rw [seed_normalized,seed_normalized,seed_normalized]
      simp only [affineNumerator,PowerSeries.smul_eq_C_mul]

theorem scaled_interior {r R : ℕ} (hr : r ≤ R) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < 1) : ((2:ℝ)^r/2^R)*‖x‖ < 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg hx0]
  have hp : (2:ℝ)^r/2^R ≤ 1 := by
    rw [div_le_one (by positivity : (0:ℝ) < 2^R)]
    exact pow_le_pow_right₀ (by norm_num) hr
  exact (mul_le_of_le_one_left hx0 hp).trans_lt hx1

private theorem seed_ne_zero_interior {r R : ℕ} (hr : 1 ≤ r) (hrR : r ≤ R)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : seedValue r R x ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (by norm_num)
    (seedValue_ge_one r R hr hx0 (scaled_interior hrR hx0 hx1)))

private def affineDenominatorValue (r R : ℕ) (x : ℝ) : ℝ :=
  seedValue r R x*seedValue 4 R x*seedValue 3 R x

private def affineNumeratorValue (r R : ℕ) (x : ℝ) : ℝ :=
  ((r:ℝ)*rawValue r R x)*seedValue 4 R x*seedValue 3 R x-
    ((r:ℝ)-3)*((4*rawValue 4 R x)*seedValue r R x*seedValue 3 R x)+
    ((r:ℝ)-4)*((3*rawValue 3 R x)*seedValue r R x*seedValue 4 R x)

private theorem denominator_value {r R : ℕ} (hr : 5 ≤ r) (hrR : r ≤ R)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasValue (x/2^R) (affineDenominator r) (affineDenominatorValue r R x) := by
  exact ((seed_hasValue r R (by omega) (scaled_interior hrR hx0 hx1)).mul
    (seed_hasValue 4 R (by decide) (scaled_interior (by omega) hx0 hx1))).mul
    (seed_hasValue 3 R (by decide) (scaled_interior (by omega) hx0 hx1))

private theorem numerator_value {r R : ℕ} (hr : 5 ≤ r) (hrR : r ≤ R)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasValue (x/2^R) (affineNumerator r) (affineNumeratorValue r R x) := by
  have hs (a : ℕ) (ha : 1 ≤ a) (haR : a ≤ R) :=
    seed_hasValue a R ha (scaled_interior haR hx0 hx1)
  have hh (a : ℕ) (ha : 1 ≤ a) (haR : a ≤ R) :=
    harmonic_hasValue a R ha (scaled_interior haR hx0 hx1)
  have h := ((((hh r (by omega) hrR).mul (hs 4 (by decide) (by omega))).mul
    (hs 3 (by decide) (by omega))).sub
    ((((hh 4 (by decide) (by omega)).mul (hs r (by omega) hrR)).mul
      (hs 3 (by decide) (by omega))).smul ((r:ℚ)-3))).add
    ((((hh 3 (by decide) (by omega)).mul (hs r (by omega) hrR)).mul
      (hs 4 (by decide) (by omega))).smul ((r:ℚ)-4))
  simpa only [affineNumerator,affineNumeratorValue,Rat.cast_sub,Rat.cast_natCast,
    Rat.cast_ofNat,Nat.cast_ofNat] using h

private theorem evaluated_quotient {r R : ℕ} (hr : 5 ≤ r) (hrR : r ≤ R)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    affineNumeratorValue r R x/affineDenominatorValue r R x=affineValue r R x := by
  have hsr := seed_ne_zero_interior (by omega : 1 ≤ r) hrR hx0 hx1
  have hs3 := seed_ne_zero_interior (by decide : 1 ≤ 3) (by omega : 3 ≤ R) hx0 hx1
  have hs4 := seed_ne_zero_interior (by decide : 1 ≤ 4) (by omega : 4 ≤ R) hx0 hx1
  unfold affineNumeratorValue affineDenominatorValue affineValue harmonicValue
  field_simp [hsr,hs3,hs4]
  ring

/-- Every formal rational relation among the affine harmonic corrections
holds for their actual real values throughout the common positive disk. -/
theorem affine_relation_evaluates {ι : Type*} (s : Finset ι) (e : ι → ℕ) (a : ι → ℚ)
    (R : ℕ) (he : ∀ i ∈ s, 5 ≤ e i) (hR : ∀ i ∈ s, e i ≤ R)
    (hrel : ∑ i ∈ s,a i • affineHarmonic (e i)=0)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑ i ∈ s,(a i:ℝ)*affineValue (e i) R x=0 := by
  have h := quotient_relation s (fun i ↦ affineHarmonic (e i))
    (fun i ↦ affineDenominator (e i)) (fun i ↦ affineNumerator (e i))
    (fun i ↦ affineDenominatorValue (e i) R x)
    (fun i ↦ affineNumeratorValue (e i) R x) a
    (fun i _ ↦ affine_numerator_identity (e i))
    (fun i hi ↦ denominator_value (he i hi) (hR i hi) hx0 hx1)
    (fun i hi ↦ numerator_value (he i hi) (hR i hi) hx0 hx1)
    (fun i hi ↦ by
      unfold affineDenominatorValue
      exact mul_ne_zero (mul_ne_zero
        (seed_ne_zero_interior (by have := he i hi; omega) (hR i hi) hx0 hx1)
        (seed_ne_zero_interior (by decide) (by have := he i hi; have := hR i hi; omega) hx0 hx1))
        (seed_ne_zero_interior (by decide) (by have := he i hi; have := hR i hi; omega) hx0 hx1)) hrel
  convert h using 1
  apply sum_congr rfl
  intro i hi
  rw [evaluated_quotient (he i hi) (hR i hi) hx0 hx1]

theorem smaller_affine_analytic (r R : ℕ) (hr : 5 ≤ r) (hrR : r < R) :
    AnalyticAt ℝ (affineValue r R) 1 :=
  ((smaller_harmonic_analytic r R (by omega) hrR).sub
    (analyticAt_const.mul (smaller_harmonic_analytic 4 R (by decide) (by omega)))).add
    (analyticAt_const.mul (smaller_harmonic_analytic 3 R (by decide) (by omega)))

end
end BinomialPowerSums.Coincident.HarmonicRank
