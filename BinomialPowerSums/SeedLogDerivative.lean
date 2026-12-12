import BinomialPowerSums.SeedLogTransfer
import BinomialPowerSums.SeedTranscendence
import BinomialPowerSums.CompanionJetsCriterion

/-! # Transcendence of every seed logarithmic derivative

For each ordinary and alternating exponent at least three, the seed has
constant coefficient one and integral coefficients. Its logarithmic
derivative therefore also has integral coefficients. The Lucas transfer
forces a hypothetical algebraic logarithmic derivative to be rational,
contradicting the first-order obstruction.
-/

namespace BinomialPowerSums.LucasRelations

open CompanionJets Companions PowerSeries DifferentialBound
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

private theorem order_of_log_relation (f g : ℤ⟦X⟧) (hg : f * g = derivative ℤ f)
    (P Q : Polynomial ℤ) (hp : P ≠ 0) (he : (P : ℤ⟦X⟧) * g = (Q : ℤ⟦X⟧)) :
    HasRationalOrderAtMost 1 (map (Int.castRingHom ℚ) f) := by
  let φ := Int.castRingHom ℚ
  have hφ : Function.Injective φ := Int.cast_injective
  have hp' : P.map φ ≠ 0 := by
    intro hz
    exact hp (Polynomial.map_injective φ hφ (hz.trans (Polynomial.map_zero φ).symm))
  let R : Fin (1+1) → Polynomial ℚ := ![-Q.map φ,P.map φ]
  let ι := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  refine ⟨fun i ↦ ι (R i), ⟨1, (map_ne_zero_iff ι (RatFunc.algebraMap_injective ℚ)).mpr hp'⟩, ?_⟩
  apply (rationalOperatorAnnihilates_iff_of_clear (μ := 1) (fun i ↦ ι (R i)) 1 R
    one_ne_zero (by intro i; rw [map_one,one_mul]) _).mpr
  rw [Fin.sum_univ_two]
  change ((-Q.map φ : Polynomial ℚ) : ℚ⟦X⟧) * map φ f +
    ((P.map φ) : ℚ⟦X⟧) * derivative ℚ (map φ f) = 0
  rw [← derivative_base_change, ← hg, Polynomial.coe_neg, Polynomial.polynomial_map_coe,
    Polynomial.polynomial_map_coe, ← he, map_mul, map_mul]
  ring

/-- A Lucas series of constant coefficient one with no first-order
rational annihilator has transcendental logarithmic derivative. -/
theorem Digits.log_transcendental {f : ℤ⟦X⟧} (hd : Digits f) (h0 : constantCoeff f = 1)
    (ho : ¬ HasRationalOrderAtMost 1 (map (Int.castRingHom ℚ) f)) :
    Transcendental (RatFunc ℂ)
      ((derivative ℂ (map (Int.castRingHom ℂ) f) : LaurentSeries ℂ) /
        (map (Int.castRingHom ℂ) f : LaurentSeries ℂ)) := by
  have hu : IsUnit f := isUnit_iff_constantCoeff.mpr (by rw [h0]; exact isUnit_one)
  obtain ⟨a,ha⟩ := hu.exists_right_inv
  let g := a * derivative ℤ f
  have hg : f * g = derivative ℤ f := by unfold g; rw [← mul_assoc, ha, one_mul]
  let φ := map (Int.castRingHom ℂ)
  let ι := algebraMap ℂ⟦X⟧ (LaurentSeries ℂ)
  have hn : ι (φ f) ≠ 0 := ((hu.map φ).map ι).ne_zero
  have he : ι (derivative ℂ (φ f)) / ι (φ f) = ι (φ g) := by
    apply (div_eq_iff hn).mpr
    rw [← derivative_base_change, ← hg, map_mul, map_mul, mul_comm]
  intro hx
  change IsAlgebraic (RatFunc ℂ) (ι (derivative ℂ (φ f)) / ι (φ f)) at hx
  rw [he] at hx
  obtain ⟨P,Q,hp,hq⟩ := hd.log_rational h0 g hg hx
  exact ho (order_of_log_relation f g hg P Q hp hq)

private theorem map_integer_series (R : Type) [CommRing R] (u : ℕ → ℤ) :
    map (Int.castRingHom R) (mk u) = mk (fun n ↦ (u n : R)) := by
  ext n
  simp

/-- All ordinary exponents at least three. -/
theorem ordinary_log_transcendental (r : ℕ) (hr : 3 ≤ r) :
    Transcendental (RatFunc ℂ)
      (jet (fun n ↦ (ordinary r n : ℚ)) 1 / jet (fun n ↦ (ordinary r n : ℚ)) 0) := by
  let u : ℕ → ℤ := fun n ↦ ordinary r n
  have h : Digits (mk u) := by
    unfold Digits
    simp_rw [map_integer_series]
    exact ordinary_digits (by omega : 0 < r)
  have ho : ¬ HasRationalOrderAtMost 1 (map (Int.castRingHom ℚ) (mk u)) := by
    simpa [u,map_integer_series] using ordinary_no_order_one hr
  simpa [jet,map_integer_series,u] using h.log_transcendental (by simp [u]) ho

/-- All normalized alternating exponents at least three. -/
theorem alternating_log_transcendental (r : ℕ) (hr : 3 ≤ r) :
    Transcendental (RatFunc ℂ)
      (jet (fun n ↦ (alternating r n : ℚ)) 1 / jet (fun n ↦ (alternating r n : ℚ)) 0) := by
  let u : ℕ → ℤ := fun n ↦ alternating r n
  have h : Digits (mk u) := by
    unfold Digits
    simp_rw [map_integer_series]
    exact alternating_digits (by omega : 0 < r)
  have ho : ¬ HasRationalOrderAtMost 1 (map (Int.castRingHom ℚ) (mk u)) := by
    simpa [u,map_integer_series] using alternating_no_order_one hr
  simpa [jet,map_integer_series,u] using h.log_transcendental (by simp [u]) ho

/-- Uniform label version for the solution-space indexing of §12. -/
theorem seed_log_transcendental (f : Label) :
    Transcendental (RatFunc ℂ)
      (laurentD (series (f.companion f.seedIndex)) / series (f.companion f.seedIndex)) := by
  change Transcendental (RatFunc ℂ)
    (laurentD (jet (f.companion f.seedIndex) 0) / jet (f.companion f.seedIndex) 0)
  rw [laurentD_jet]
  cases f with
  | ordinary s =>
    change Transcendental (RatFunc ℂ)
      (jet (ordinaryCompanion (s+3) 0) 1 / jet (ordinaryCompanion (s+3) 0) 0)
    rw [show ordinaryCompanion (s+3) 0 = (fun n ↦ (ordinary (s+3) n : ℚ)) by ext n; simp]
    exact ordinary_log_transcendental _ (by omega)
  | alternating s =>
    change Transcendental (RatFunc ℂ)
      (jet (alternatingCompanion (s+3) 0) 1 / jet (alternatingCompanion (s+3) 0) 0)
    rw [show alternatingCompanion (s+3) 0 = (fun n ↦ (alternating (s+3) n : ℚ)) by ext n; simp]
    exact alternating_log_transcendental _ (by omega)

/-- The ordinary quartic logarithmic derivative in Laurent coordinates. -/
theorem ordinary_log_four :
    Transcendental (RatFunc ℂ)
      (laurentD (series (fun n ↦ (ordinary 4 n : ℚ))) / series (fun n ↦ (ordinary 4 n : ℚ))) := by
  let u := fun n ↦ (ordinary 4 n : ℚ)
  change Transcendental (RatFunc ℂ) (laurentD (jet u 0) / jet u 0)
  rw [laurentD_jet]
  exact ordinary_log_transcendental 4 (by decide)

end
end BinomialPowerSums.LucasRelations
