import BinomialPowerSums.FourierHalfLattice
import BinomialPowerSums.FourierSliceTransform
import BinomialPowerSums.FourierRowApproximation

/-! # Periodization of the actual deformed binomial row

Poisson summation matches the two-sided binomial Fourier series with a
finite cosine polynomial on the odd angular slices. The omitted tails in
the finite binomial row vanish to order at least the exponent.
-/

namespace BinomialPowerSums.FourierPeriodization

open FourierSlices FourierBeta FourierJets FourierSliceTransform Filter Asymptotics
open scoped FourierTransform Topology

noncomputable section

/-- Exact sampling identity for the bilateral centered Fourier coefficients. -/
theorem kernel_series_eq_sliceModes (r n : ℕ) (hr : 2 ≤ r) (hn : 0<n) (t : ℝ)
    (ht : |t| ≤ 1/2) :
    (∑' m : ℤ, (-1:ℂ)^m * kernel (2*n) ((n:ℤ)+m) t ^ r) = sliceModes r n t := by
  have hd : r-1+1 = r := by omega
  obtain ⟨_,hC⟩ := finiteKernelRow_error r n hr
  have hF (m : ℤ) : 𝓕 (sliceDensity (r-1) n t) m = kernel (2*n) ((n:ℤ)+m) t ^ r := by
    simpa only [hd] using fourier_sliceDensity (r-1) n hn t m
  have hs : Summable fun m : ℤ ↦ 𝓕 (sliceDensity (r-1) n t) m := by
    simpa only [hF] using (hC t ht).1
  have hp := poisson_sliceDensity (r-1) n hn t hs
  simp only [hF] at hp
  exact hp.symm.trans (slices_half_lattice r n hr hn t)

/-- Through every degree strictly less than `r`, the row generating
the signed rational companions has exactly the odd-slice Fourier modes. -/
theorem finiteKernelRow_sub_sliceModes (r n : ℕ) (hr : 2 ≤ r) (hn : 0<n) :
    (fun t ↦ finiteKernelRow r n t - sliceModes r n t) =O[𝓝 0] (fun t : ℝ ↦ t^r) := by
  obtain ⟨C,hC⟩ := finiteKernelRow_error r n hr
  apply Asymptotics.IsBigO.of_bound C
  have h : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ 1/2 :=
    (continuous_abs.continuousAt (x := (0:ℝ))).eventually_le_const (by norm_num)
  filter_upwards [h] with t ht
  rw [← kernel_series_eq_sliceModes r n hr hn t ht]
  simpa only [Real.norm_eq_abs, abs_pow] using (hC t ht).2

end
end BinomialPowerSums.FourierPeriodization
