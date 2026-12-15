import BinomialPowerSums.SignedFreedomLogModes
import BinomialPowerSums.SignedFreedomDigits

/-!
# Exact logarithmic moments of the even signed harmonic correction

The centered cosine calculation produces the mean of the two
harmonic increments. Reflection in the midpoint of the even row
identifies their signed sums. Half-lattice sampling then gives the
real logarithmic moments of the normalized angular slices.
-/

namespace BinomialPowerSums.SignedFreedom.Digits

open LogKernel FourierSlices Companions Finset
noncomputable section

private def summand (r n k : ℕ) : ℂ :=
  (-1:ℂ)^k*((2*n).choose k:ℂ)^r * (r*(H (2*n)-H (2*n-k)))

private theorem sum_eq (r n : ℕ) :
    (evenH r (2*n):ℂ) = ∑ k ∈ range (2*n+1), summand r n k := by
  simp [evenH,harmonic,summand,H,reciprocalWeight]

private theorem reflected (r n k : ℕ) (hk : k ≤ 2*n) :
    summand r n k + summand r n (2*n-k) = (-1:ℂ)^k *
      (2*r*((2*n).choose k:ℂ)^r * (H (2*n) - (H k + H (2*n-k))/2)) := by
  have he : (-1:ℂ)^(2*n-k) = (-1:ℂ)^k := by
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two k,
      show (2*n-k)%2 = k%2 by omega]
  rw [summand,summand,he,Nat.choose_symm hk,Nat.sub_sub_self hk]
  ring

private theorem modes_even (r n : ℕ) (hr : 2 ≤ r) (hn : 0<n) :
    modes r n = (-1:ℂ)^n * (2 * (evenH r (2*n):ℂ)) := by
  rw [finite_modes r n hr hn,sum_eq,two_mul (∑ k ∈ range (2*n+1), summand r n k)]
  congr 1
  have he := sum_range_reflect (summand r n) (2*n+1)
  simp only [Nat.add_sub_cancel] at he
  conv_rhs =>
    rhs
    rw [← he]
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun k hk ↦ (reflected r n k (mem_range_succ_iff.mp hk)).symm)

/-- Exact formula for the signed harmonic velocity at every positive
even row. The normalization uses angles in radians and omits the
negative slices, already paired with their positive partners. -/
theorem log_moment (r n : ℕ) (hr : 2 ≤ r) (hn : 0<n) :
    ((-1:ℝ)^n * (evenH r (2*n):ℝ)) = ∑ h : Fin (r/2),
      (((2*Real.pi)^(r-1))⁻¹ * ∫ x in FourierSlices.angleBox (r-1),
        Real.log (FourierSlices.sliceKernel (r-1) ((2*(h.val:ℝ)+1)*Real.pi) x) *
          (FourierSlices.sliceKernel (r-1) ((2*(h.val:ℝ)+1)*Real.pi) x)^n) := by
  change _ = ∑ h : Fin (r/2), slice r h.val n
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,
    Complex.ofReal_one,Complex.ofReal_ratCast]
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  rw [← modes,modes_even r n hr hn]
  ring

end
end BinomialPowerSums.SignedFreedom.Digits
