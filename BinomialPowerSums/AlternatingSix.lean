import BinomialPowerSums.MainTheorems

/-! # The alternating spectrum at exponent six

In the table in §3 of the manuscript the middle spectral value is rational.
The two exterior values are sixth powers of the conjugate units 2 ± √3.
Their trace and norm give the quadratic factor in the characteristic.
-/

namespace BinomialPowerSums

open Polynomial Filter Characteristic Spectra Moment

/-- The three angular values of the normalized alternating sequence at r = 6. -/
theorem alternating_six_values :
    alternatingValue 6 0 = (2 + Real.sqrt 3)^6 ∧
    alternatingValue 6 1 = 64 ∧
    alternatingValue 6 2 = (2 - Real.sqrt 3)^6 := by
  have doubled (k : ℕ) : alternatingValue 6 k = (2 + 2 * Real.cos (2 * angle 6 (2*k+1)))^6 := by
    rw [alternatingValue, pow_mul, Real.cos_two_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [doubled, show 2 * angle 6 (2*0+1) = Real.pi/6 by norm_num [angle]; ring,
      Real.cos_pi_div_six]
    ring
  · rw [doubled, show 2 * angle 6 (2*1+1) = Real.pi/2 by norm_num [angle]; ring,
      Real.cos_pi_div_two]
    norm_num
  · rw [doubled, show 2 * angle 6 (2*2+1) = Real.pi - Real.pi/6 by norm_num [angle]; ring,
      Real.cos_pi_sub, Real.cos_pi_div_six]
    ring

/-- The normalized alternating row at exponent six in the manuscript's table. -/
theorem alternating_six_spectrum :
    spectrumPolynomial ℂ 6 12 (-1) (-1) = (X - 64) * (X^2 - 2702*X + 1) := by
  let a : ℂ := 2 + (Real.sqrt 3 : ℂ)
  let b : ℂ := 2 - (Real.sqrt 3 : ℂ)
  have hsum : a + b = 4 := by dsimp [a,b]; ring
  have hnorm : a*b = 1 := by
    have hs : (Real.sqrt 3 : ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    dsimp [a,b]
    linear_combination -hs
  have htrace₃ : a^3 + b^3 = 52 := by
    calc
      _ = (a+b)^3 - 3*(a*b)*(a+b) := by ring
      _ = 52 := by rw [hsum, hnorm]; norm_num
  have htrace₆ : a^6 + b^6 = 2702 := by
    calc
      _ = (a^3+b^3)^2 - 2*(a*b)^3 := by ring
      _ = 2702 := by rw [htrace₃, hnorm]; norm_num
  obtain ⟨h₀, h₁, h₂⟩ := alternating_six_values
  rw [show 12 = 2*6 by decide, alternating_product (by decide : 0 < 6)]
  change (∏ k : Fin 3, (X - C (alternatingValue 6 k : ℂ))) = _
  rw [Fin.prod_univ_three]
  change (X - C (alternatingValue 6 0 : ℂ)) * (X - C (alternatingValue 6 1 : ℂ)) *
    (X - C (alternatingValue 6 2 : ℂ)) = _
  rw [h₀, h₁, h₂]
  push_cast
  calc
    _ = (X - 64) * (X^2 - C (a^6+b^6)*X + C ((a*b)^6)) := by
      simp only [a,b,map_add,map_mul,map_pow,map_sub,C_ofNat]
      ring
    _ = _ := by rw [htrace₆, hnorm]; simp only [C_ofNat, one_pow, C_1]

/-- Every complex polynomial recurrence of T₆ has the displayed cubic as a
divisor of its leading characteristic polynomial. -/
theorem alternating_six_characteristic_dvd {m D : ℕ} (P : Fin (m+1) → ℂ[X])
    (hd : ∀ i, (P i).natDegree ≤ D)
    (hp : ∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n:ℂ)*(alternating 6 (n+i.val):ℂ) = 0) :
    (X - 64) * (X^2 - 2702*X + 1) ∣ leadingColumn P D := by
  rw [← alternating_six_spectrum]
  exact alternating_characteristic_dvd (by decide : 2 ≤ 6) P hd hp

end BinomialPowerSums
