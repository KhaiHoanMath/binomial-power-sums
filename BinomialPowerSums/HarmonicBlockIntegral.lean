import BinomialPowerSums.HarmonicShellIntegral
import BinomialPowerSums.RationalBlockKernel

/-! # Rational integrals of the harmonic monomial generating functions -/

namespace BinomialPowerSums.HarmonicPeriods

open Finset MeasureTheory TorusSymbol Complex
open scoped ComplexConjugate

/-- On its explicit domain of absolute convergence, the bivariate series
carrying an arbitrary fixed harmonic monomial is the integral of a rational
kernel over its fixed torus and cube chain. -/
theorem hasSum_integral_rationalBlock (s : ℕ) (e : (Bool × ℕ) →₀ ℕ) (x y : ℂ)
    (h : (2:ℝ)^s*(‖x‖+‖y‖)<1) :
    HasSum (fun n : ℕ ↦ ∑ k ∈ range (n+1), (n.choose k:ℂ)*x^(n-k)*y^k*mixedIntegral s e (n-k) k)
      (∫ z, rationalBlockKernel e (x*torusProduct z.1) (y*conj (torusProduct z.1)) z.2
        ∂(torusHaar (Fin s)).prod (blockMeasure e)) := by
  convert hasSum_integral_shell s e x y h using 1
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (ae_block_interior e)] with z hz
  exact (shell_tsum_eq_rational _ _ _ _ ((norm_torus_arguments_le _ _ _ _).trans_lt h) hz).symm

end BinomialPowerSums.HarmonicPeriods
