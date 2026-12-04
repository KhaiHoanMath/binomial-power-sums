import BinomialPowerSums.OrdinaryDigitCoefficients
import BinomialPowerSums.AlternatingDigitFactors

/-! # Homogeneous centered coefficients in signed digit expansions -/

namespace BinomialPowerSums.AlternatingDigitExpansion

open Finset PowerSeries Companions
open OrdinaryDigitExpansion hiding digitResidual digitResidual_lifted digitResidual_axis digitResidual_homogeneous
  digitResidual_reflect top_axis_coefficient

noncomputable section

/-- The signed polynomial residual also has homogeneous centered coefficients. -/
theorem digitResidual_lifted {m : ℕ} (P : Fin (m+1) → Polynomial ℚ) (r b : ℕ) :
    Lifted (fun a v => digitResidual P r b a ((a+v)/2)) := by
  unfold digitResidual
  apply lift_sum
  intro i _
  apply lift_mul (by simpa only [div_eq_mul_inv,mul_comm,one_mul] using lift_parameter_scaled (P i) b (1/2))
  apply lift_sum
  intro t _
  exact lift_mul (lift_const _) (lift_column r (2*(b+i.val)) t)

private theorem row_reflect (a j : ℚ) (r n : ℕ) :
    (∑ t ∈ range (2*n+1), C ((-1:ℚ)^(n+t)*((2*n).choose t : ℚ)^r) * digitSeries a (a-j) r (2*n) t) =
      ∑ t ∈ range (2*n+1), C ((-1:ℚ)^(n+t)*((2*n).choose t : ℚ)^r) * digitSeries a j r (2*n) t := by
  rw [← sum_range_reflect (fun t => C ((-1:ℚ)^(n+t)*((2*n).choose t : ℚ)^r) *
    digitSeries a (a-j) r (2*n) t) (2*n+1)]
  apply sum_congr rfl
  intro t ht
  have h := mem_range_succ_iff.mp ht
  have hs : (-1:ℚ)^(n+(2*n-t)) = (-1)^(n+t) := by
    rw [neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two (n+t)]
    congr 1
    omega
  simp only [Nat.add_sub_cancel,Nat.choose_symm h,hs,digitSeries,Nat.sub_sub_self h,sub_sub_cancel]
  ring

private theorem digitResidual_reflect {m : ℕ} (P : Fin (m+1) → Polynomial ℚ) (r b : ℕ) (a j : ℚ) :
    digitResidual P r b a (a-j) = digitResidual P r b a j := by
  simp only [digitResidual,row_reflect]

private theorem row_axis (j : ℚ) (r n : ℕ) :
    (∑ t ∈ range (2*n+1), C ((-1:ℚ)^(n+t)*((2*n).choose t : ℚ)^r) * digitSeries 0 j r (2*n) t)
      = rescale (-j) (alternatingSeries r n) := by
  rw [alternatingSeries,map_mul,map_pow,map_neg,map_one,rescale_row]
  unfold row digitSeries
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  simp only [zero_mul,map_zero,add_zero,one_mul,prod_const_one,zero_sub,neg_neg,
    Int.cast_pow,Int.cast_natCast,Int.cast_mul,Int.cast_neg,Int.cast_one,pow_add,map_mul,map_pow,map_neg,map_one,map_natCast,neg_mul]
  ring

/-- On the pure second-variable axis the deformation is the signed companion series. -/
theorem digitResidual_axis {m : ℕ} (P : Fin (m+1) → Polynomial ℚ) (r b : ℕ) (j : ℚ) :
    digitResidual P r b 0 j =
      ∑ i, C ((P i).eval (b:ℚ)) * rescale (-j) (alternatingSeries r (b+i.val)) := by
  simp only [digitResidual,row_axis,zero_div,map_zero,zero_mul,add_zero,Polynomial.comp_C,Polynomial.coe_C]

/-- The extreme binary form coefficient is the normalized recurrence on the
corresponding alternating companion. -/
theorem top_axis_coefficient {m : ℕ} (P : Fin (m+1) → Polynomial ℚ) (r b J : ℕ) :
    coeff (2*J) (digitResidual P r b 0 (1/2)) =
      (∑ i, (P i).eval (b:ℚ) * alternatingCompanion r J (b+i.val)) / 2^(2*J) := by
  rw [digitResidual_axis,map_sum,sum_div]
  apply sum_congr rfl
  intro i _
  rw [coeff_C_mul,coeff_rescale]
  change _ = _ * coeff (2*J) (alternatingSeries r (b+i.val)) / _
  rw [Even.neg_pow ⟨J, by omega⟩,div_pow,one_pow]
  ring

/-- Centered high digits in a signed recurrence enter through even powers.
At an even degree the extreme coefficient gives the actual companion residual. -/
theorem digitResidual_homogeneous
    {m : ℕ} (P : Fin (m+1) → Polynomial ℚ) (r b d : ℕ) :
    ∃ q : ℕ → ℚ, (∀ a j : ℚ, coeff d (digitResidual P r b a j) =
      ∑ h ∈ range (d/2+1), q (2*h)*a^(d-2*h)*(2*j-a)^(2*h)) ∧
      (∀ J : ℕ, d = 2*J → q d =
        (∑ i, (P i).eval (b:ℚ) * alternatingCompanion r J (b+i.val))/2^(2*J)) := by
  obtain ⟨f,hf,he⟩ := digitResidual_lifted P r b d
  obtain ⟨q,hq,H⟩ := binary_even d f hf
  refine ⟨q,fun a j => ?_,fun J hJ => ?_⟩
  · have e1 := he a (2*j-a)
    have e2 := he a (-(2*j-a))
    dsimp only at e1 e2
    rw [show (a+(2*j-a))/2=j by ring] at e1
    rw [show (a+ -(2*j-a))/2=a-j by ring,digitResidual_reflect] at e2
    have hh := H a (2*j-a)
    change (MvPolynomial.eval ![a,2*j-a] f + MvPolynomial.eval ![a,-(2*j-a)] f)/2 = _ at hh
    rw [e1,e2] at hh
    linarith
  · subst d
    rw [hq]
    have H := he 0 1
    dsimp only at H
    rw [zero_add] at H
    exact H.trans (top_axis_coefficient P r b J)

end
end BinomialPowerSums.AlternatingDigitExpansion
