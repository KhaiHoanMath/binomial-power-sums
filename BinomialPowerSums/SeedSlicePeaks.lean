import BinomialPowerSums.SeedSliceGaussian

/-! # Uniform control of all odd modes by the first spectral value -/
namespace BinomialPowerSums.LucasRelations
open Real Finset FourierSlices MeasureTheory Set
noncomputable section
set_option maxHeartbeats 150000 in
theorem oddSlice_upper {r n : ℕ} (hr : 3 ≤ r) (hn : 0 < n) (h : Fin (r/2)) :
    oddSlice r h n ≤ Spectra.alternatingValue r 0 ^ n / ((n:ℝ)+1) := by
  have hR : ((r-1:ℕ):ℝ)+1 = r := by rw [Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; ring
  have hh := h.isLt
  have hp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  let b := ((2*(h:ℝ)+1)*π) / r
  have hb : b/2 ∈ arc := by
    have hlt : b < π := (div_lt_iff₀ hp).mpr (by
      rw [mul_comm π]; apply mul_lt_mul_of_pos_right _ pi_pos
      exact_mod_cast (by omega : 2*h.val+1 < r))
    have hpos : 0 < b := by unfold b; positivity
    exact ⟨by linarith [pi_pos],by linarith⟩
  have hB : (((r-1:ℕ):ℝ)+1)*b = (2*(h:ℝ)+1)*π := by rw [hR]; unfold b; field_simp
  have he : (2*cos (b/2))^(2*(r-1+1)) = Spectra.alternatingValue r h := by
    rw [show r-1+1 = r by omega, Spectra.alternatingValue_eq,
      show b/2 = (2*(h:ℝ)+1)*π/(2*r) by unfold b; ring]
  have hv := (Spectra.alternatingValue_pos r h).le
  let i : Fin (r/2) := ⟨0, by omega⟩
  have hz : i ≤ h := Nat.zero_le _
  have hle := (Spectra.alternating_strictAnti r).antitone hz
  dsimp only [i] at hle
  have hpow := pow_le_pow_left₀ hv hle n
  have hw := width_factor hn (d:=r-1) (by omega)
  have hh' := mul_le_mul hpow hw (by positivity) (pow_nonneg (hv.trans hle) _)
  rw [← he] at hh'
  rw [div_eq_mul_one_div (Spectra.alternatingValue r 0 ^ n)]
  unfold oddSlice
  refine le_trans ?_ hh'
  exact slice_gaussian (d:=r-1) (s:=(2*(h:ℝ)+1)*π) (b:=b) hb hB n hn

end
end BinomialPowerSums.LucasRelations
