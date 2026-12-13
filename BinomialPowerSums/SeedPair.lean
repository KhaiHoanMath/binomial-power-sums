import BinomialPowerSums.SeedPairCriterion
import BinomialPowerSums.PrimeJetInterior

/-! # Separating the Dixon seed from the first two ordinary seeds

The ordinary series has a finite positive value at 1/27. The Dixon
series diverges logarithmically there. The two-series test applies to
every monomial quotient. This includes the quartic ordinary seed, whose
own boundary is not needed in this proof.
-/

namespace BinomialPowerSums.LucasRelations
open Filter Topology PrimeJet PrimeJet.Dixon CompanionJets
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

private theorem power_value {x a : ℂ} {f : ℂ⟦X⟧} (h : Value x f a) (k : ℕ) :
    Value x (f^k) (a^k) := by
  induction k with
  | zero => simpa using value_polynomial x 1
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul h

private theorem slow_product {f g : ℂ⟦X⟧} {z u v : ℝ → ℂ} {a c : ℂ}
    (hf : (f : LaurentSeries ℂ) ≠ 0)
    (hu : ∀ᶠ t in atTop, Value (z t) f (u t)) (hv : ∀ᶠ t in atTop, Value (z t) g (v t))
    (hz : Tendsto z atTop (𝓝 c)) (ha : a ≠ 0) (ht : Tendsto u atTop (𝓝 a))
    (hn : ∀ᶠ t in atTop, v t ≠ 0) (hw : Tendsto (fun t ↦ (v t)⁻¹) atTop (𝓝 0))
    (hs : ∀ k : ℕ, Tendsto (fun t ↦ (z t-c)*v t^k) atTop (𝓝 0))
    (i j n : ℕ) (h : 0 < n) :
    Transcendental (RatFunc ℂ)
      ((f : LaurentSeries ℂ)^i * (g : LaurentSeries ℂ)^n / (f : LaurentSeries ℂ)^j) := by
  have hl := (ht.pow i).div (ht.pow j) (pow_ne_zero j ha)
  have hne : ((f ^ j : ℂ⟦X⟧) : LaurentSeries ℂ) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero j hf
  rw [← map_pow, ← map_pow, ← map_mul, ← map_pow]
  refine quotient_slow_transcendental _ _ z (fun t ↦ u t^i * v t^n) (fun t ↦ u t^j) c
    hne ?_ ?_ hz ?_ ?_ ?_
  · filter_upwards [hu,hv] with t h₁ h₂
    exact (power_value h₁ i).mul (power_value h₂ n)
  · filter_upwards [hu] with t h₁
    exact power_value h₁ j
  · filter_upwards [ht.eventually_ne ha,hn] with t h₁ h₂
    exact ⟨mul_ne_zero (pow_ne_zero i h₁) (pow_ne_zero n h₂),pow_ne_zero j h₁⟩
  · have hh := ((ht.pow j).div (ht.pow i) (pow_ne_zero i ha)).mul (hw.pow n)
    rw [zero_pow h.ne',mul_zero] at hh
    apply hh.congr
    intro t
    simp only [Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv, mul_inv, inv_inv, inv_pow]
    ring
  · intro k
    have hh := (hs (n*k)).mul (hl.pow k)
    rw [zero_mul] at hh
    apply hh.congr
    intro t
    simp only [pow_mul, mul_pow, Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv]
    ring

private theorem map_mk (R : Type) [CommRing R] (u : ℕ → ℤ) :
    PowerSeries.map (Int.castRingHom R) (PowerSeries.mk u) = PowerSeries.mk (fun i ↦ (u i : R)) := by
  ext n
  simp

theorem ordinary_dixon_seeds {r : ℕ} (hr : 3 ≤ r) (hl : r ≤ 4) :
    AlgebraicIndependent (RatFunc ℂ)
      ![series (fun n ↦ (ordinary r n : ℚ)), series (fun n ↦ (alternating 3 n : ℚ))] := by
  let f := PowerSeries.mk (fun n ↦ (ordinary r n : ℤ))
  let g := PowerSeries.mk (alternating 3)
  have hf : Digits f := by
    unfold Digits f
    simp_rw [map_mk]
    exact ordinary_digits (by omega : 0 < r)
  have hg : Digits g := by
    unfold Digits g
    simp_rw [map_mk]
    exact alternating_digits (by decide : 0 < 3)
  have hp : complexSeries f = series (fun n ↦ (ordinary r n : ℚ)) := by
    simp [f, complexSeries, series, map_mk]
  have hq : complexSeries g = series (fun n ↦ (alternating 3 n : ℚ)) := by
    simp [g, complexSeries, series, map_mk]
  rw [← hp, ← hq]
  refine independent_of_quotients hf hg (by simp [f]) (by simp [g]) ?_ ?_
  · simpa [f, map_mk] using ordinary_no_order_one hr
  intro i j n hn
  rw [hp, hq]
  have hne : series (fun n ↦ (ordinary r n : ℚ)) ≠ 0 := by
    intro h
    apply ordinary_transcendental hr
    rw [h]
    exact isAlgebraic_zero
  simp only [series, Rat.cast_natCast, Rat.cast_intCast] at hne ⊢
  obtain ⟨u,a,ha,hu,hf'⟩ := ordinary_interior (by omega : 0 < r) hl
  refine slow_product (z:=fun t ↦ (radius t:ℂ)/27) (v:=fun t ↦ (radial t:ℂ)) (c:=1/27)
    hne hf' ?_ ?_ ha hu ?_ ?_ ?_ i j n hn
  · filter_upwards [radial_estimate] with t ht
    simpa [Value] using ht.1
  · simpa using radius_limit.ofReal.div_const 27
  · filter_upwards [radial_limit.eventually (eventually_gt_atTop 0)] with t ht
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  · simpa using radial_limit.inv_tendsto_atTop.ofReal
  · intro k
    have hh := (radial_slow k).ofReal.mul_const (-(1:ℂ)/27)
    rw [Complex.ofReal_zero, zero_mul] at hh
    apply hh.congr
    intro t
    unfold radius
    push_cast
    ring

end
end BinomialPowerSums.LucasRelations
