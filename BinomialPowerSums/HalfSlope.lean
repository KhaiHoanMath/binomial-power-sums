import BinomialPowerSums.HalfSlopeRow
import BinomialPowerSums.HalfSlopeSides
import BinomialPowerSums.HalfSlopeLift
import BinomialPowerSums.HalfWronskian

/-! # The slope at the first alternating pole

At the half-prime boundary the second term of the normalized
coefficient is the leading term times `s/2`, where the binomial
exponent is `s+1`. This correction is independent of the positive
deformation index, and distinguishes different binomial exponents.
-/

namespace BinomialPowerSums.Companions.HalfSlope
open PowerSeries Finset
noncomputable section

theorem numerator {p n s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 2*n = p+1) (hs : 2 ≤ s) (j : ℕ) :
    let M := Nat.lcmUpto (p+1)
    let D : R p := (M/p : ℕ)
    ∃ z : ℤ, (M : ℚ)^(2*j) * alternatingCompanion (s+1) j n = z ∧
      2 * (z : R p) = (p : R p) * (-((-1 : R p)^n) * ((s+1 : ℕ) : R p) *
        D^(2*j) * (halfPrimeCoefficient s j : R p) * (2 + (s:R p)*p)) := by
  dsimp only
  let M := Nat.lcmUpto (p+1)
  let D : R p := (M/p : ℕ)
  let w (i : ℕ) : ℤ := (M/(i+1) : ℕ)
  let v (i : ℕ) : R p := (M/(i+1) : ℕ)
  let g := (-1 : PowerSeries ℤ)^n * row (-1) (s+1) (p+1) w
  let z := coeff (2*j) g
  refine ⟨z, ?_, ?_⟩
  · have h := rescale_row_eq_integer (-1) (s+1) (p+1) M (fun _ hi => succ_dvd_rowLCM hi)
    have h' : rescale (M : ℚ) (alternatingSeries (s+1) n) =
        PowerSeries.map (Int.castRingHom ℚ) g := by simp [alternatingSeries, g, h, w, hn]
    simpa only [alternatingCompanion, coeff_rescale, coeff_map, Int.coe_castRingHom]
      using congrArg (coeff (2*j)) h'
  · let F := geometric (-D)^(s+1) * (1+2*C D*X) + geometric D^(s+1) * (1-2*C D*X)
    have hm : PowerSeries.map (Int.castRingHom (R p)) (row (-1) (s+1) (p+1) w) =
        row (-1) (s+1) (p+1) v := by
      simp only [map_row, w, v, Int.coe_castRingHom, Int.cast_natCast]
    have hrow : 2 * row (-1) (s+1) (p+1) v =
        -((s+1 : ℕ) : P p) * (2 + (s : P p)*(p:P p)) * (p:P p) * F := by
      obtain ⟨ha,hb⟩ := slope_sides hp hp2 (s+1)
      rw [row_pair hp hp2 (show 3 ≤ s+1 by omega), ha, hb]
      unfold F D M
      rw [Nat.cast_succ,add_sub_cancel_right]
      ring
    have hseries : 2 * PowerSeries.map (Int.castRingHom (R p)) g =
        C ((-1 : R p)^n * (-((s+1 : ℕ) : R p)) * (p : R p) * (2 + (s:R p)*p)) * F := by
      simp only [g, map_mul, map_pow, map_neg, map_one, hm, map_natCast, map_add, map_ofNat]
      rw [mul_left_comm, hrow]
      ring
    rw [two_mul] at hseries
    have h := congrArg (coeff (2*j)) hseries
    rw [map_add, ← two_mul] at h
    simp only [coeff_map, Int.coe_castRingHom, coeff_C_mul, F, coeff_halfPrime_series] at h
    change 2 * (z : R p) = (p : R p) * (-((-1 : R p)^n) * ((s+1 : ℕ) : R p) *
        D^(2*j) * (halfPrimeCoefficient s j : R p) * (2 + (s:R p)*p))
    rw [show 2 * (z : R p) = _ from h]
    ring

end
end BinomialPowerSums.Companions.HalfSlope

namespace BinomialPowerSums.HalfBlocks
open PowerSeries Filter Companions

theorem slope (s j : ℕ) (hs : 2 ≤ s) (hj : 0 < j) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      padicNorm p (((p:ℚ)^(2*j-1) * alternatingCompanion (s+1) j (edge p) -
        (-1:ℚ)^(edge p) * ((halfPrimeCoefficient s j : ℚ)/2) * coeff 0 (H s) *
          (1 + (p:ℚ)*s/2)) / p) < 1 := by
  filter_upwards [eventually_gt_atTop 2] with p ho hp
  have he : 2*edge p = p+1 := by
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two ho.ne'
    simp only [edge,PrimeJet.front]
    omega
  obtain ⟨z,hx,hz⟩ := HalfSlope.numerator hp ho.ne' he hs j
  rw [coeff_zero_eq_constantCoeff, H_zero]
  exact slope_lift hp ho hj hx hz

end BinomialPowerSums.HalfBlocks
