import BinomialPowerSums.DeformedPeriods

/-! # Integrating the bivariate generating series with arbitrary harmonic blocks -/

namespace BinomialPowerSums.HarmonicPeriods

open Finset Set MeasureTheory Filter TorusSymbol Complex
open scoped Topology ComplexConjugate

noncomputable section

@[fun_prop] private theorem continuous_kernel (q a : ℕ) : Continuous (kernel q a) := by
  unfold kernel
  fun_prop

@[fun_prop] private theorem continuous_blockKernel (e : (Bool × ℕ) →₀ ℕ) (a b : ℕ) :
    Continuous (blockKernel e a b) := by
  unfold blockKernel
  fun_prop

/-- Every cube coordinate lies in the open interval almost everywhere for
the product chain. This removes the apparent singularities of the geometric quotients. -/
theorem ae_block_interior (e : (Bool × ℕ) →₀ ℕ) :
    ∀ᵐ v ∂blockMeasure e, ∀ (i : Block e) (k : Fin (i.1.val.2+1)), v i k ∈ Set.Ioo 0 1 := by
  rw [ae_all_iff]
  intro i
  let S : Set (Fin (i.1.val.2+1) → ℝ) := Set.univ.pi (fun _ ↦ Set.Ioo 0 1)
  have hS : S =ᵐ[volume] cube (i.1.val.2+1) := Measure.pi_Ioo_ae_eq_pi_Icc
  have H : ∀ᵐ x ∂volume.restrict (cube (i.1.val.2+1)), x ∈ S := by
    rw [Measure.restrict_congr_set hS.symm]
    exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  have H' := (Measure.tendsto_eval_ae_ae (μ := fun i : Block e ↦ volume.restrict (cube (i.1.val.2+1))) (i := i)).eventually H
  exact H'.mono fun z hz k ↦ hz k (mem_univ _)

/-- A harmonic monomial in a row of total degree `n` grows at most as the
fixed power of `n` counting its harmonic factors. -/
theorem blockKernel_abs_le (e : (Bool × ℕ) →₀ ℕ) {n a b : ℕ} (ha : a≤n) (hb : b≤n)
    {v : (i : Block e) → Fin (i.1.val.2+1) → ℝ}
    (hv : ∀ i k, v i k ∈ Set.Ioo 0 1) : |blockKernel e a b v| ≤ (n:ℝ)^(Fintype.card (Block e)) := by
  have hK (i : Block e) (k : ℕ) : |kernel (i.1.val.2+1) k (v i)| ≤ k := by
    have hV : 0 ≤ ∏ j, v i j := prod_nonneg fun j _ ↦ (hv i j).1.le
    have hV' : ∏ j, v i j ≤ 1 := prod_le_one (fun j _ ↦ (hv i j).1.le) (fun j _ ↦ (hv i j).2.le)
    rw [kernel,abs_of_nonneg (sum_nonneg fun j _ ↦ pow_nonneg hV j)]
    simpa using sum_le_sum (s := range k) (g := fun _ ↦ (1:ℝ)) (fun j _ ↦ pow_le_one₀ hV hV')
  rw [blockKernel,Finset.abs_prod]
  calc
    _ ≤ ∏ _ : Block e, (n:ℝ) := by
      apply prod_le_prod (fun i _ ↦ abs_nonneg _)
      intro i _
      refine (hK i _).trans ?_
      split <;> exact_mod_cast (by first | exact ha | exact hb)
    _ = _ := by simp

/-- The integrable majorant for a homogeneous shell is a polynomial times a
geometric sequence on the entire open polydisc of the rational torus period. -/
theorem norm_shell_le (e : (Bool × ℕ) →₀ ℕ) (n : ℕ) (A B : ℂ)
    {v : (i : Block e) → Fin (i.1.val.2+1) → ℝ} (hv : ∀ i k, v i k ∈ Set.Ioo 0 1) :
    ‖shell e n A B v‖ ≤ (n:ℝ)^(Fintype.card (Block e))*(‖A‖+‖B‖)^n := by
  unfold shell
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range (n+1), (n:ℝ)^(Fintype.card (Block e)) * (‖B‖^k * ‖A‖^(n-k) * n.choose k) := by
      apply sum_le_sum
      intro k hk
      simp only [norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      have h := blockKernel_abs_le e (Nat.sub_le n k) (mem_range_succ_iff.mp hk) hv
      calc
        _ ≤ ((n.choose k:ℝ)*‖A‖^(n-k)*‖B‖^k)*((n:ℝ)^Fintype.card (Block e)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
    _ = _ := by rw [← mul_sum, ← add_pow, add_comm ‖B‖ ‖A‖]

/-- Norm estimate for the two generating variables after specialization to the torus. -/
theorem norm_torus_arguments_le (s : ℕ) (x y : ℂ) (z : Fin s → UnitAddCircle) :
    ‖x*torusProduct z‖+‖y*conj (torusProduct z)‖ ≤ (2:ℝ)^s*(‖x‖+‖y‖) := by
  simp only [norm_mul,Complex.norm_conj]
  rw [← add_mul,mul_comm ((2:ℝ)^s)]
  gcongr
  simpa using norm_torusProduct_le z

/-- Summing all total degrees and integrating over the mixed torus/cube
chain gives the actual series of mixed periods. -/
theorem hasSum_integral_shell (s : ℕ) (e : (Bool × ℕ) →₀ ℕ) (x y : ℂ)
    (h : (2:ℝ)^s*(‖x‖+‖y‖)<1) :
    HasSum (fun n : ℕ ↦ ∑ k ∈ range (n+1), (n.choose k:ℂ)*x^(n-k)*y^k*mixedIntegral s e (n-k) k)
      (∫ z, (∑' n : ℕ, shell e n (x*torusProduct z.1) (y*conj (torusProduct z.1)) z.2)
        ∂(torusHaar (Fin s)).prod (blockMeasure e)) := by
  let μ := (torusHaar (Fin s)).prod (blockMeasure e)
  let R := (2:ℝ)^s*(‖x‖+‖y‖)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let V := (i : Block e) → Fin (i.1.val.2+1) → ℝ
  let F (n : ℕ) (z : (Fin s→UnitAddCircle) × V) :=
    shell e n (x*torusProduct z.1) (y*conj (torusProduct z.1)) z.2
  let M := Fintype.card (Block e)
  have hv : ∀ᵐ z ∂μ, ∀ i k, z.2 i k ∈ Set.Ioo 0 1 :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (ae_block_interior e)
  have hb (n : ℕ) : ∀ᵐ z ∂μ, ‖F n z‖ ≤ (n:ℝ)^M*R^n := by
    filter_upwards [hv] with z hz
    apply (norm_shell_le e n _ _ hz).trans
    gcongr
    exact norm_torus_arguments_le s x y z.1
  have H (n : ℕ) : Integrable (F n) μ :=
    Integrable.of_bound (show Continuous (F n) by dsimp [F,shell]; fun_prop).aestronglyMeasurable _ (hb n)
  have hs := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) M (r := R) (by simpa [Real.norm_of_nonneg hR] using h)
  have hS : Summable (fun n ↦ ∫ z, ‖F n z‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun n ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) _ (hs.mul_left (μ.real univ))
    intro n
    simpa only [integral_const,smul_eq_mul] using integral_mono_ae (H n).norm (integrable_const _) (hb n)
  apply (hasSum_integral_of_summable_integral_norm H hS).congr_fun
  intro n
  symm
  change (∫ z, shell e n (x*torusProduct z.1) (y*conj (torusProduct z.1)) z.2 ∂μ) = _
  unfold shell
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro k _
    unfold mixedIntegral
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [mul_pow,mul_pow]
    ring
  · intro k hk
    apply Integrable.of_bound (show Continuous _ by fun_prop).aestronglyMeasurable
      ((n.choose k:ℝ)*(‖x‖*2^s)^(n-k)*(‖y‖*2^s)^k*(n:ℝ)^M)
    filter_upwards [hv] with z hz
    simp only [norm_mul,Complex.norm_natCast,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj]
    have hT : ‖torusProduct z.1‖ ≤ 2^s := by simpa using norm_torusProduct_le z.1
    gcongr
    exact blockKernel_abs_le e (Nat.sub_le n k) (mem_range_succ_iff.mp hk) hz

end
end BinomialPowerSums.HarmonicPeriods
