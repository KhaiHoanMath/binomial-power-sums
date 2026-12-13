import BinomialPowerSums.LucasFamilySeries

/-! # Separating a product at its first positive singularity

Suppose that `P F = Q G`, with the positive radius of `F` smaller than
that of `G`. Positivity forces `P` to vanish at that radius. If `F` has
at most logarithmic power growth then `P F` tends to zero, so that `Q`
also vanishes. Cancellation and descent in the degree yield a contradiction.
-/

namespace BinomialPowerSums.LucasRelations
open Filter Topology Finset PowerSeries
open scoped PowerSeries Polynomial
noncomputable section

variable {F G : ℝ⟦X⟧} {R U : ℝ}

/-- Every polynomial zero absorbs growth bounded by a power of a logarithm. -/
theorem Slow.vanish (hf : Slow F R) (P : ℝ[X]) (hp : P.eval R = 0) :
    Tendsto (fun t ↦ P.eval (approach R t) * realValue F (approach R t)) atTop (𝓝 0) := by
  obtain ⟨D,rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hp
  obtain ⟨d,C,_,h⟩ := hf
  have hlim : Tendsto (fun t ↦ Real.exp (-t) * realValue F (approach R t)) atTop (𝓝 0) := by
    have hu := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).const_mul C
    rw [mul_zero] at hu
    apply squeeze_zero_norm' _ hu
    filter_upwards [h] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left ht.2 (Real.exp_pos _).le).trans_eq (by ring)
  have hv := ((D.continuous.tendsto R).comp (approach_limit R)).mul hlim
  have hz := hv.const_mul (-R)
  rw [mul_zero,mul_zero] at hz
  apply hz.congr
  intro t
  simp only [Function.comp_apply,Polynomial.eval_mul,Polynomial.eval_sub,
    Polynomial.eval_X,Polynomial.eval_C,approach]
  ring

private theorem polynomial_comparison (P Q : ℝ[X])
    (he : (P : ℝ⟦X⟧) * F = (Q : ℝ⟦X⟧) * G)
    {x : ℝ} (hf : Converges F x) (hg : Converges G x) :
    P.eval x * realValue F x = Q.eval x * realValue G x := by
  have h := congrArg (fun H ↦ realValue H x) he
  rw [realValue_mul (polynomial_converges P x) hf, realValue_mul (polynomial_converges Q x) hg,
    show realValue (P : ℝ⟦X⟧) x = _ from (polynomial_sum P x).tsum_eq,
    show realValue (Q : ℝ⟦X⟧) x = _ from (polynomial_sum Q x).tsum_eq] at h
  exact h

private theorem common_zero (hr : 0 < R) (hu : R < U) (hg : Normalized G)
    (hi : ∀ x, 0 < x → x < U → Converges G x) (hf : Slow F R)
    (P Q : ℝ[X]) (he : (P : ℝ⟦X⟧) * F = (Q : ℝ⟦X⟧) * G) (hp : P.eval R = 0) :
    Q.eval R = 0 := by
  have hq := ((Q.continuous.tendsto R).comp (approach_limit R)).abs
  have hl := (hf.vanish P hp).abs
  rw [abs_zero] at hl
  apply abs_eq_zero.mp
  refine le_antisymm (le_of_tendsto_of_tendsto hq hl ?_) (abs_nonneg _)
  obtain ⟨_,_,_,h⟩ := hf
  filter_upwards [h,approach_inside hr] with t ht hx
  have hs := hi _ hx.1 (hx.2.trans hu)
  rw [polynomial_comparison P Q he ht.1 hs,abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) ((hg.value_ge hx.1.le hs).trans (le_abs_self _))

/-- A series of slow boundary growth with nonnegative coefficients
cannot have a rational quotient with a normalized nonnegative series
converging on a strictly larger interval. -/
theorem separate_by_radius (hr : 0 < R) (hu : R < U)
    (hf : Normalized F) (hg : Normalized G) (hs : Slow F R)
    (hi : ∀ x, 0 < x → x < R → Converges F x)
    (ho : ∀ x, R < x → ¬ Converges F x)
    (hg' : ∀ x, 0 < x → x < U → Converges G x)
    (P Q : ℝ[X]) (hp : P ≠ 0) (hq : Q ≠ 0) :
    (P : ℝ⟦X⟧) * F ≠ (Q : ℝ⟦X⟧) * G := by
  intro he
  have hP := polynomial_boundary_zero hf.nonneg hr hi ho P hu (by
    intro x hx hx'
    rw [he]
    exact (polynomial_converges Q x).mul (hg' x (hr.trans hx) hx'))
  have hQ := common_zero hr hu hg hg' hs P Q he hP
  obtain ⟨p,hp'⟩ := Polynomial.dvd_iff_isRoot.mpr hP
  obtain ⟨q,hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hQ
  have hpn : p ≠ 0 := by intro h; simp [hp',h] at hp
  have hqn : q ≠ 0 := by intro h; simp [hq',h] at hq
  have hl : p.natDegree < P.natDegree := by
    rw [hp',Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hpn,
      Polynomial.natDegree_X_sub_C]
    omega
  rw [hp',hq',Polynomial.coe_mul,Polynomial.coe_mul,mul_assoc,mul_assoc] at he
  have hne : ((Polynomial.X - Polynomial.C R : ℝ[X]) : ℝ⟦X⟧) ≠ 0 :=
    Polynomial.coe_eq_zero_iff.not.mpr (Polynomial.X_sub_C_ne_zero _)
  exact separate_by_radius hr hu hf hg hs hi ho hg' p q hpn hqn (mul_left_cancel₀ hne he)
termination_by P.natDegree

end
end BinomialPowerSums.LucasRelations
