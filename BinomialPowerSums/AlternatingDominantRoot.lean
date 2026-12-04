import BinomialPowerSums.AlternatingMaximum
import BinomialPowerSums.EndpointMoments

/-! # The alternating ratio limit and the dominant characteristic root -/

namespace BinomialPowerSums.Moment

open TorusSymbol Spectra MeasureTheory Filter Topology
open scoped Polynomial

/-- The ratios of consecutive alternating binomial sums converge to the
largest real critical value of the squared torus symbol. -/
theorem alternating_ratio_limit {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun n ↦ (alternating r (n+1):ℝ) / (alternating r n:ℝ))
      atTop (𝓝 (alternatingValue r 0)) := by
  let d := r-1
  have hd : Fintype.card (Fin d)+1 = r := by simp [d]; omega
  let : Nonempty (Fin d) := ⟨⟨0,by dsimp [d]; omega⟩⟩
  let ν := alternatingValue r 0
  let f := fun x : Fin d → UnitAddCircle ↦ (2*(torusProduct x).im)^2
  have hν : 0 < ν := alternatingValue_pos r ⟨0,by omega⟩
  have hm := alternating_symbol_maximum (ι := Fin d)
  simp only [hd] at hm
  obtain ⟨hb,x,hx⟩ := hm
  have hlim := normalized_moment_ratio (torusHaar (Fin d)) (fun x ↦ f x/ν)
    (by dsimp [f]; fun_prop) (fun x ↦ div_nonneg (sq_nonneg _) hν.le)
    (fun x ↦ (div_le_one hν).mpr (hb x)) ⟨x,by rw [show f x = ν from hx, div_self hν.ne']⟩
  have hI (n : ℕ) : (∫ x, (f x/ν)^n ∂torusHaar (Fin d)) = (alternating r n:ℝ) / ν^n := by
    simp only [div_pow, integral_div]
    have h := alternating_pushforward_moment (ι := Fin d) n
    rw [alternatingMeasure, integral_map (by fun_prop) (by fun_prop), hd] at h
    rw [show (∫ x, f x^n ∂torusHaar (Fin d)) = (alternating r n:ℝ) from h]
  simp only [hI] at hlim
  have h' := hlim.mul_const ν
  rw [one_mul] at h'
  apply h'.congr'
  filter_upwards with n
  rw [pow_succ]
  field_simp [hν.ne']

/-- Every eventual complex-polynomial recurrence for the alternating sequence
has its dominant trigonometric value as a root of the leading column. -/
theorem alternating_dominant_characteristic_root {r : ℕ} (hr : 2 ≤ r)
    {M D : ℕ} (p : Fin (M+1) → ℂ[X]) (hd : ∀ j, (p j).natDegree ≤ D)
    (hu : ∀ᶠ n : ℕ in atTop, ∑ j, (p j).eval (n:ℂ)*(alternating r (n+j.val):ℂ) = 0) :
    (leadingColumn p D).IsRoot (alternatingValue r 0 : ℂ) := by
  apply leadingColumn_root_of_ratio p hd (fun n ↦ (alternating r n : ℂ)) _
    (Filter.Eventually.of_forall fun n ↦ by exact_mod_cast (alternating_pos hr n).ne') hu
  simpa using (alternating_ratio_limit hr).ofReal

end BinomialPowerSums.Moment
