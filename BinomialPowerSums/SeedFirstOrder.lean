import BinomialPowerSums.InhomogeneousExpansion
import BinomialPowerSums.SeedWronskian

/-! # The first-order obstruction from a companion

A first-order equation on the seed gives an inhomogeneous equation
on a companion. Eliminating the order-zero coefficient forces the
Wronskian to be a rational function times the seed. This contradicts
the first exceptional denominator of the companion.
-/

namespace BinomialPowerSums.LucasRelations
open DifferentialEquation DifferentialBound PowerSeries Filter
open scoped RatFunc PowerSeries LaurentSeries
noncomputable section

theorem no_order_one (f g : Series) (hf0 : coeff 0 f = 1)
    (hf : ∀ n, ∃ z : ℤ, coeff n f = z)
    (hg : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ m : ℕ, 0 < m ∧ m ≤ p ∧
      (∀ i < m, denExponent p (coeff i g) = 0) ∧
      (if m = p then 1 else 0) < denExponent p (coeff m g))
    (ht : RationalOutputTransfer f g) : ¬ HasRationalOrderAtMost 1 f := by
  let ι := HahnSeries.ofPowerSeries ℤ ℚ
  let ψ := algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
  let φ := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  have hi : Function.Injective ι := HahnSeries.ofPowerSeries_injective
  have hf' : ι f ≠ 0 := (map_ne_zero_iff _ hi).mpr (by
    intro h
    simp [h] at hf0)
  rintro ⟨R,⟨i,hi'⟩,he⟩
  obtain ⟨z,hz⟩ := (ht 1 R).mpr he
  rw [operatorValue, Fin.sum_univ_two] at hz
  rw [Fin.sum_univ_two] at he
  change ψ (R 0) * ι f + ψ (R 1) * ι (derivative ℚ f) = 0 at he
  change ψ (R 0) * ι g + ψ (R 1) * ι (derivative ℚ g) = ψ z at hz
  have h1 : R 1 ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul, add_zero] at he
    have h0 := (map_eq_zero_iff ψ ψ.injective).mp ((mul_eq_zero.mp he).resolve_right hf')
    fin_cases i
    · exact hi' h0
    · exact hi' h
  let t := z / R 1
  have hv : ι (f * derivative ℚ g - derivative ℚ f * g) = ψ t * ι f := by
    rw [map_sub, map_mul, map_mul, show ψ t = ψ z / ψ (R 1) from map_div₀ ψ z (R 1)]
    apply mul_left_cancel₀ ((map_ne_zero_iff ψ ψ.injective).mpr h1)
    rw [← mul_assoc (ψ (R 1)) (_ / _), mul_div_cancel₀ _ ((map_ne_zero_iff ψ ψ.injective).mpr h1)]
    linear_combination ι f * hz - ι g * he
  refine seed_wronskian f g hf0 hf hg t.num t.denom t.denom_ne_zero (hi ?_)
  have hcoe (p : Polynomial ℚ) : ι (p : Series) = ψ (φ p) := RatFunc.coe_coe p
  have hd := (map_ne_zero_iff φ (RatFunc.algebraMap_injective ℚ)).mpr t.denom_ne_zero
  have hn : φ t.denom * t = φ t.num := by
    rw [mul_comm]
    exact (eq_div_iff hd).mp t.num_div_denom.symm
  rw [map_mul, hcoe, hv, ← mul_assoc, ← map_mul, hn, map_mul, hcoe]

end
end BinomialPowerSums.LucasRelations
