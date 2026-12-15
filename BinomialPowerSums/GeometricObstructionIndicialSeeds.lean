import BinomialPowerSums.SeedSharpOrders

/-! # The longest logarithmic chain of every seed equation

At exponent r ≥ 2, every Euler equation of either seed admits an
explicit restored logarithmic solution of degree r−2 whose leading
logarithmic coefficient is a nonzero multiple of the seed. For the
alternating family the logarithmic solution is first produced after
quadratic pullback. Returning to the original indicial variable shows
that X^(r−1) divides the initial symbol in both cases.
-/

namespace BinomialPowerSums.SeedSharp

open Polynomial TensorChains SeedFactorialContinuation SeedBesselTensorContinuation
  SeedBesselProductContinuation SeedBesselBasisContinuation
  SeedOrdinaryProductRankContinuation SeedIndicialBound DifferentialBound
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {s d : ℕ} {ε : ℚ} {Q : Fin (d+1) → ℚ[X]}

/-- The top of the longest tensor chain survives restoration, and
its last nonzero logarithmic derivative is the distinguished seed. -/
theorem longest_solution (hs : 0 < s) (hε : ε*ε = 1)
    (h : applyOperator Q (restore (s+1) (primitive (s+1) ε 0)) = 0) :
    ∃ (f : LogSeries ℚ) (c : ℚ), c ≠ 0 ∧ applyOperator Q f = 0 ∧
      logDerivative^[s-1] f = c • restore (s+1) (primitive (s+1) ε 0) ∧
      logDerivative^[s] f = 0 := by
  let j : Fin (s+1) := 0
  let v := chain ℚ j (2*s)
  let u := productMap (s+1) ε v
  let f := restore (s+1) (logDerivative^[s+1] u)
  have hj : 2*s < len j := by simp only [len,j,Fin.val_zero]; omega
  obtain ⟨c,hc,hv⟩ := lower_chain_top ℚ j (2*s) hj
  refine ⟨f,c,hc,restored_equation hs ε hε Q h v,?_⟩
  have hm : Function.Commute (restore (K := ℚ) (s+1)) logDerivative :=
    restore_logDerivative _
  have hf (k : ℕ) : logDerivative^[k] f =
      restore (s+1) (productMap (s+1) ε ((lower ℚ (s+1) ^ (k+(s+1))) v)) := by
    unfold f
    rw [← hm.iterate_right,← Function.iterate_add_apply]
    exact congrArg (restore (s+1)) (productMap_iterate _ _ _ _)
  constructor
  · rw [hf,show s-1+(s+1)=2*s by omega,show (lower ℚ (s+1) ^ (2*s)) v = _ from hv,
      map_smul,productMap_bottom]
    exact (restoreLinear (s+1)).map_smul c (primitive (s+1) ε 0)
  · rw [hf,show (lower ℚ (s+1) ^ (s+(s+1))) v = 0 from
      lower_chain_zero ℚ j (2*s) _ hj (by omega),map_zero]
    exact (restoreLinear (s+1)).map_zero

/-- At zero the last logarithmic derivative is already visible on the
constant Taylor coefficient, so the root is forced at exponent zero. -/
theorem indicial_divisibility (hs : 0 < s) (hε : ε*ε = 1)
    (h : applyOperator Q (restore (s+1) (primitive (s+1) ε 0)) = 0) :
    X^s ∣ Q 0 := by
  by_cases h0 : Q 0 = 0
  · rw [h0]
    exact dvd_zero _
  obtain ⟨f,c,hc,hf,hc0,_⟩ := longest_solution hs hε h
  have htop : derivative^[s-1] (f 0) ≠ 0 := by
    have hconst : restore (s+1) (primitive (s+1) ε 0) 0 = 1 := by
      rw [primitive_zero]
      simp [restore,convolution,factorialPolynomial,falling,action]
    rw [← iterate_logDerivative_apply,hc0,Pi.smul_apply,hconst]
    exact smul_ne_zero hc one_ne_zero
  have hact := first_row (Q := Q) (k := 0) (by simp) hf 0 (by simp)
  rw [Nat.cast_zero] at hact
  have hz := (indicial_kernel h0 0 _).mp hact
  have hle : s ≤ rootMultiplicity 0 (Q 0) := by
    by_contra! hlt
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le
      (show rootMultiplicity 0 (Q 0) ≤ s-1 by omega)
    apply htop
    rw [hk,add_comm,Function.iterate_add_apply,hz]
    exact iterate_derivative_zero
  have hd := (pow_dvd_pow X hle).trans (show X ^ rootMultiplicity 0 (Q 0) ∣ Q 0 by
    simpa only [map_zero,sub_zero] using pow_rootMultiplicity_dvd (Q 0) 0)
  exact hd

/-- Every ordinary recurrence valid on all coefficients forces
multiplicity at least r−1 at the zero indicial root. -/
theorem ordinary_indicial {r : ℕ} (hr : 2 ≤ r)
    (he : EulerEquation Q (fun n => (ordinary r n : ℚ))) :
    X^(r-1) ∣ Q 0 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have h := (SeedEulerTransfer.translate_iff Q _).mp he
  rw [ordinary_input] at h
  simpa [SeedEulerTransfer.translate] using indicial_divisibility (by omega : 0 < s)
    (show (1 : ℚ)*1=1 by norm_num) h

/-- The same forced multiplicity for the original alternating
recurrence, before the quadratic change of variable. -/
theorem alternating_indicial {r : ℕ} (hr : 2 ≤ r)
    (he : EulerEquation Q (fun n => (alternating r n : ℚ))) :
    X^(r-1) ∣ Q 0 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have h := (SeedEulerTransfer.translate_iff (SeedEulerTransfer.double Q) _).mp
    ((SeedEulerTransfer.double_iff Q _).mp he)
  change applyOperator _ (SeedEulerTransfer.evenInput _) = 0 at h
  rw [alternating_input] at h
  have hd : X^s ∣ (Q 0).comp (C (1/2)*X) := by
    simpa [SeedEulerTransfer.translate,SeedEulerTransfer.double] using
      indicial_divisibility (by omega : 0 < s) (show (-1 : ℚ)*(-1)=1 by norm_num) h
  obtain ⟨p,hp⟩ := hd
  have hc := congrArg (fun q : ℚ[X] => q.comp (C 2*X)) hp
  have hx : (C (1/2)*X : ℚ[X]).comp (C 2*X) = X := by
    rw [mul_comp,C_comp,X_comp,← mul_assoc,← map_mul]
    norm_num
  simp only [comp_assoc,hx,comp_X,mul_comp,pow_comp,X_comp,mul_pow] at hc
  rw [Nat.add_sub_cancel,hc]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

end
end BinomialPowerSums.SeedSharp
