import BinomialPowerSums.CenteredMoments
import BinomialPowerSums.DigitFactors

/-! # Recovering an entire homogeneous digit residual from its binomial moments -/

namespace BinomialPowerSums.OrdinaryDigitExpansion

open Finset PowerSeries Polynomial
noncomputable section

/-- A homogeneous even form whose binomial-weighted evaluations vanish on
every positive row is identically zero. -/
theorem homogeneous_coefficients_zero {r d : ℕ} (hr : 0<r) (q : ℕ → ℚ)
    (u : ℚ → ℚ → ℚ)
    (hexp : ∀ a j : ℚ, u a j =
      ∑ h ∈ range (d/2+1), q (2*h)*a^(d-2*h)*(2*j-a)^(2*h))
    (hz : ∀ a : ℕ, 0<a → ∑ j ∈ range (a+1), (a.choose j:ℚ)^r*u a j=0) :
    ∀ i ≤ d/2, q (2*i)=0 := by
  let c (i : Fin (d/2+1)) : ℂ := q (2*i.val)
  have htest (a : ℕ) (ha : 0<a) : ∑ i, c i*(centeredMoment r i.val a:ℂ)=0 := by
    suffices hh : ∑ i : Fin (d/2+1), (q (2*i.val):ℝ)*centeredMoment r i.val a=0 by
      dsimp [c]
      exact_mod_cast hh
    have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    have he (i : Fin (d/2+1)) (j : ℕ) : (a:ℝ)^d * ((2*(j:ℝ)-a)/a)^(2*i.val) =
        (a:ℝ)^(d-2*i.val)*(2*(j:ℝ)-a)^(2*i.val) := by
      rw [div_pow,show (a:ℝ)^d = (a:ℝ)^(d-2*i.val)*(a:ℝ)^(2*i.val) by
        rw [← pow_add]; congr 1; have := i.isLt; omega]
      field_simp
    have h := congrArg ((↑) : ℚ → ℝ) (hz a ha)
    push_cast at h
    apply (mul_right_inj' (pow_ne_zero d ha')).mp
    rw [mul_zero]
    rw [← h,mul_sum]
    simp only [centeredMoment,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [hexp]
    push_cast
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (q (2*i):ℝ)*(a:ℝ)^(d-2*i)*(2*(j:ℝ)-a)^(2*i))]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    linear_combination ((q (2*i.val):ℝ) * (a.choose j:ℝ)^r) * he i j
  intro i hi
  have := centeredMoment_independent hr c htest ⟨i,by omega⟩
  change ((q (2*i):ℚ):ℂ)=0 at this
  exact_mod_cast this

/-- The prime coefficient identities and homogeneity together recover
the recurrence for each admissible deformation coefficient. -/
theorem reverse_transfer_from_digit_identities {m r : ℕ} (hr : 0<r)
    (P : Fin (m+1) → ℚ[X]) (b : ℕ)
    (homogeneous : ∀ d : ℕ, ∃ q : ℕ → ℚ, (∀ a j : ℚ,
      coeff d (digitResidual P r b a j) = ∑ h ∈ range (d/2+1),
        q (2*h)*a^(d-2*h)*(2*j-a)^(2*h)) ∧
      (∀ J : ℕ, d=2*J → q d = (∑ i, (P i).eval (b:ℚ) * Companions.ordinaryCompanion r J (b+i.val))/2^(2*J)))
    (weighted : ∀ (a d : ℕ), 0<a → d<r →
      (∀ j ≤ a, ∀ e < d, coeff e (digitResidual P r b a j)=0) →
      ∑ j ∈ range (a+1), (a.choose j:ℚ)^r * coeff d (digitResidual P r b a j)=0)
    (J : ℕ) (hJ : 2*J < r) :
    ∑ i, (P i).eval (b:ℚ)*Companions.ordinaryCompanion r J (b+i.val)=0 := by
  have hcoeff (d : ℕ) (hd : d<r) : ∀ a j : ℚ, coeff d (digitResidual P r b a j)=0 := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      obtain ⟨q,he,_⟩ := homogeneous d
      have hq := homogeneous_coefficients_zero hr q _ he
        (fun a ha ↦ weighted a d ha hd (fun j _ e he' ↦ ih e he' (by omega) a j))
      intro a j
      rw [he]
      exact sum_eq_zero (fun i hi ↦ by rw [hq i (by have := mem_range.mp hi; omega),zero_mul,zero_mul])
  obtain ⟨q,he,ht⟩ := homogeneous (2*J)
  have hq := homogeneous_coefficients_zero hr q _ he
    (fun a ha ↦ weighted a _ ha hJ (fun j _ e h ↦ hcoeff e (by omega) a j))
  have hz := hq J (by omega)
  rw [ht J rfl] at hz
  exact (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero _ (by norm_num))

end
end BinomialPowerSums.OrdinaryDigitExpansion
