import BinomialPowerSums.DominantRoot
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# A shift-ratio test for a singular leading coefficient

Suppose that on a cofinal sequence of indices a(n), every fixed forward
shift of the coefficient divided by the unshifted coefficient tends to
the corresponding power of λ. Every differential annihilator has leading
coefficient vanishing at the reciprocal of λ.
-/

namespace BinomialPowerSums.Moment

open Polynomial Finset Filter Topology
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 700000

private theorem factorial_limit (k i : ℕ) :
    Tendsto (fun n : ℕ => ((n+k).ascFactorial i : ℂ) / (n:ℂ)^i) atTop (𝓝 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hreal : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    have hinv : Tendsto (fun n : ℕ => (n:ℂ)⁻¹) atTop (𝓝 0) := by simpa using hreal.ofReal
    have h1 := (tendsto_const_nhds (x:=(1:ℂ))).add (hinv.const_mul ((k:ℂ)+i))
    rw [mul_zero,add_zero] at h1
    rw [← one_mul (1:ℂ)]
    apply (h1.mul ih).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Nat.ascFactorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_add,pow_succ]
    field_simp
    ring

variable {D M : ℕ} {a : ℕ → ℕ} {f : ℂ⟦X⟧} {z₀ : ℂ}

private theorem scaled_limit (ha : Tendsto a atTop atTop)
    (h : ∀ j : ℕ, Tendsto (fun n => PowerSeries.coeff (a n + j) f /
      PowerSeries.coeff (a n) f) atTop (𝓝 (z₀^j))) (k i : ℕ) (hi : i ≤ D) :
    Tendsto (fun n => PowerSeries.coeff (a n + k) ((PowerSeries.derivative ℂ)^[i] f) /
        (a n:ℂ)^D / PowerSeries.coeff (a n) f) atTop
      (𝓝 ((0:ℂ)^(D-i) * z₀^(k+i))) := by
  have hreal : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hinv : Tendsto (fun n : ℕ => (n:ℂ)⁻¹) atTop (𝓝 0) := by simpa using hreal.ofReal
  have hs := (((hinv.pow (D-i)).mul (factorial_limit (k+1) i)).comp ha).mul (h (k+i))
  rw [mul_one] at hs
  apply hs.congr'
  filter_upwards with n
  simp only [Function.comp_apply,PowerSeries.coeff_iterate_derivative,
    Nat.add_assoc]
  rw [show (a n:ℂ)^D = (a n:ℂ)^i * (a n:ℂ)^(D-i) by
    rw [← pow_add,Nat.add_sub_of_le hi]]
  simp only [div_eq_mul_inv,mul_inv,inv_pow]
  ring

private theorem polynomial_limit (ha : Tendsto a atTop atTop)
    (h : ∀ j : ℕ, Tendsto (fun n => PowerSeries.coeff (a n + j) f /
      PowerSeries.coeff (a n) f) atTop (𝓝 (z₀^j))) (hz : z₀ ≠ 0)
    (p : ℂ[X]) (hp : p.natDegree ≤ M) (i : ℕ) (hi : i ≤ D) :
    Tendsto (fun n => PowerSeries.coeff (a n + M)
      ((p : ℂ⟦X⟧) * (PowerSeries.derivative ℂ)^[i] f) /
        (a n:ℂ)^D / PowerSeries.coeff (a n) f) atTop
      (𝓝 ((0:ℂ)^(D-i) * z₀^(M+i) * p.eval z₀⁻¹)) := by
  have hlim := tendsto_finsetSum (range (M+1)) fun j _ =>
    (scaled_limit ha h (M-j) i hi).const_mul (p.coeff j)
  have he : ∑ j ∈ range (M+1), p.coeff j * (0^(D-i) * z₀^(M-j+i)) =
      0^(D-i) * z₀^(M+i) * p.eval z₀⁻¹ := by
    rw [eval_eq_sum_range' (n:=M+1) (by omega : p.natDegree < M+1),mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range_succ_iff.mp hj
    have hx : z₀^(M+i) = z₀^(M-j+i) * z₀^j := by rw [← pow_add]; congr 1; omega
    rw [hx,inv_pow]
    field_simp
  rw [he] at hlim
  apply hlim.congr'
  filter_upwards with n
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, sum_mul,map_sum,sum_div,sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range_succ_iff.mp hj
  rw [Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coe_mul,Polynomial.coe_C,
    Polynomial.coe_pow,Polynomial.coe_X,mul_assoc,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul',if_pos (by omega),show a n + M - j = a n+(M-j) by omega]
  ring

theorem leading_zero_of_shift_limits (ha : Tendsto a atTop atTop)
    (h : ∀ j : ℕ, Tendsto (fun n => PowerSeries.coeff (a n + j) f /
      PowerSeries.coeff (a n) f) atTop (𝓝 (z₀^j))) (hz : z₀ ≠ 0)
    (p : Fin (D+1) → ℂ[X])
    (hp : ∑ i,(p i : ℂ⟦X⟧) * (PowerSeries.derivative ℂ)^[i.val] f = 0) :
    (p (Fin.last D)).eval z₀⁻¹ = 0 := by
  let M := univ.sup (fun i => (p i).natDegree)
  have hlim := tendsto_finsetSum univ fun i _ =>
    polynomial_limit ha h hz (p i) (show (p i).natDegree ≤ M from le_sup (f:=fun i => (p i).natDegree) (mem_univ i))
      i.val (Nat.le_of_lt_succ i.isLt)
  have hzero := tendsto_nhds_unique hlim
    (tendsto_const_nhds (x:=(0:ℂ)) |>.congr' <| Eventually.of_forall fun n => by
      dsimp only
      rw [← sum_div,← sum_div,← map_sum,hp,map_zero,zero_div,zero_div])
  rw [sum_eq_single (Fin.last D)] at hzero
  · simp only [Fin.val_last,Nat.sub_self,pow_zero,one_mul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hz)
  · intro i _ hne
    have hv : i.val ≠ D := fun he => hne (Fin.ext he)
    rw [zero_pow (by omega : D-i.val ≠ 0),zero_mul,zero_mul]
  · simp

end
end BinomialPowerSums.Moment
