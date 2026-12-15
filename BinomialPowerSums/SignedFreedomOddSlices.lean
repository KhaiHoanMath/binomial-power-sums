import BinomialPowerSums.FourierHalfLattice

/-!
# The odd powers of the angular window

The even slice uses the squared product of the cosine windows. For the
odd row one copy of this product remains, with its positive sign. Pairing
the samples at half-integers still gives a finite cosine polynomial. The
phase parameter will subsequently be shifted by half a turn.
-/

namespace BinomialPowerSums.SignedFreedom.Odd

open Finset Set MeasureTheory Real Filter Asymptotics FourierSlices FourierBeta
open scoped FourierTransform

noncomputable section

/-- The extra factor in a row of length parameter `2*n+1`. -/
def weight (d : ℕ) (s : ℝ) (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (sliceKernel d s x)

theorem weight_eq (d : ℕ) (s : ℝ) (x : Fin d → ℝ) :
    weight d s x = ∏ i, cosineWindow (angles s x i) := by
  rw [weight, sliceKernel, Real.sqrt_sq]
  apply Finset.prod_nonneg
  intro i _
  unfold cosineWindow
  apply mul_nonneg (by norm_num : 0 ≤ (2:ℝ))
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · linarith [le_max_left (-π) (min π (angles s x i))]
  · have h := max_le (show -π ≤ π by linarith [pi_pos]) (min_le_left π (angles s x i))
    linarith

/-- A normalized odd power moment of a single angular slice. -/
def moment (d : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  ((2*π)^d)⁻¹ * ∫ x in angleBox d, weight d s x * sliceKernel d s x ^ n

private theorem moment_zero (d n : ℕ) (s : ℝ)
    (hs : ((d:ℝ)+1)*π ≤ |s|) : moment d s n = 0 := by
  have hz (x : Fin d → ℝ) : weight d s x = 0 := by
    have he : ∃ i, π ≤ |angles s x i| := by
      by_contra! h
      have H := Finset.sum_lt_sum_of_nonempty (s := (univ : Finset (Fin (d+1))))
        univ_nonempty (g := fun _ => π) (fun i _ ↦ h i)
      have ht := Finset.abs_sum_le_sum_abs (angles s x) univ
      have ha : ∑ i, angles s x i = s := by simp [angles, Fin.sum_univ_succ]
      rw [ha] at ht
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at H
      linarith
    obtain ⟨i,hi⟩ := he
    rw [weight_eq]
    apply Finset.prod_eq_zero (mem_univ i)
    rcases le_abs.mp hi with h | h
    · simp [cosineWindow, min_eq_left h, max_eq_right (by linarith [pi_pos] : -π ≤ π)]
    · have hx : angles s x i ≤ -π := by linarith
      simp [cosineWindow, min_eq_right (by linarith [pi_pos] : angles s x i ≤ π),
        max_eq_left hx, neg_div]
  simp [moment, hz]

private theorem continuous_moment (d n : ℕ) : Continuous (fun s => moment d s n) := by
  have h : Continuous (fun p : ℝ × (Fin d → ℝ) ↦ sliceKernel d p.1 p.2) := by
    unfold sliceKernel
    apply Continuous.pow _ 2
    apply continuous_finsetProd
    intro i _
    apply continuous_cosineWindow.comp
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change Continuous (fun p : ℝ × (Fin d → ℝ) ↦ p.1 - ∑ j, p.2 j); fun_prop
    · change Continuous (fun p : ℝ × (Fin d → ℝ) ↦ p.2 j); fun_prop
  unfold moment
  apply continuous_const.mul
  apply continuous_parametric_integral_of_continuous (s := angleBox d) _ (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  exact h.sqrt.mul (h.pow n)

private theorem moment_neg (d : ℕ) (s : ℝ) (n : ℕ) :
    moment d (-s) n = moment d s n := by
  have hb : Neg.neg ⁻¹' angleBox d = angleBox d := by
    ext x
    change (∀ i ∈ (Set.univ : Set (Fin d)), -x i ∈ Set.Icc (-π) π) ↔
      (∀ i ∈ (Set.univ : Set (Fin d)), x i ∈ Set.Icc (-π) π)
    simp only [Set.mem_univ, forall_const, Set.mem_Icc]
    constructor <;> intro h i <;> specialize h i <;> constructor <;> linarith [h.1, h.2]
  have hi := (Measure.measurePreserving_neg (volume : Measure (Fin d → ℝ))).setIntegral_preimage_emb
    (MeasurableEquiv.neg (Fin d → ℝ)).measurableEmbedding
    (fun x ↦ weight d (-s) x * sliceKernel d (-s) x ^ n) (angleBox d)
  rw [hb] at hi
  simpa only [moment, weight, sliceKernel_neg] using congrArg (((2*π)^d)⁻¹ * ·) hi.symm

/-- The modulated moment as a function of the sum of the angles in turns. -/
def density (d n : ℕ) (t s : ℝ) : ℂ :=
  (moment d (2*π*s) n : ℂ) * phase t s

private theorem compact_density (d n : ℕ) (t : ℝ) : HasCompactSupport (density d n t) := by
  refine HasCompactSupport.of_support_subset_isCompact (K := Icc (-((d:ℝ)+1)) ((d:ℝ)+1))
    isCompact_Icc ?_
  intro s hs
  by_contra h
  have hh : (d:ℝ)+1 ≤ |s| := by
    by_contra! h'
    exact h ⟨(abs_lt.mp h').1.le, (abs_lt.mp h').2.le⟩
  have hz : ((d:ℝ)+1)*π ≤ |2*π*s| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*π)]
    nlinarith [mul_le_mul_of_nonneg_right hh pi_pos.le, mul_nonneg (abs_nonneg s) pi_pos.le]
  exact hs (by simp [density, moment_zero d n _ hz])

private theorem phase_pair (h : ℕ) (t : ℝ) :
    phase t (1/2+(h:ℝ)) + phase t (-(1/2+(h:ℝ))) =
      2*(Real.cos ((2*(h:ℝ)+1)*π*t) : ℂ) := by
  let a := (2*(h:ℝ)+1)*π*t
  have hp : (↑(2*π*t) : ℂ)*Complex.I*(↑(1/2+(h:ℝ)) : ℂ) = (a : ℂ)*Complex.I := by
    push_cast; dsimp [a]; push_cast; ring
  have hm : (↑(2*π*t) : ℂ)*Complex.I*(↑(-(1/2+(h:ℝ))) : ℂ) = (-(a:ℂ))*Complex.I := by
    rw [Complex.ofReal_neg, mul_neg, hp, neg_mul]
  rw [phase, phase, hp, hm, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, Complex.ofReal_cos]
  change _ = 2*Complex.cos (a:ℂ)
  ring

def slice (r h n : ℕ) : ℝ := moment (r-1) ((2*(h:ℝ)+1)*π) n

def modes (r n : ℕ) (t : ℝ) : ℂ :=
  2*∑ h : Fin (r/2), (slice r h.val n : ℂ)*Real.cos ((2*(h.val:ℝ)+1)*π*t)

private theorem sampled (r n : ℕ) (hr : 2 ≤ r) (t : ℝ) :
    (∑' k : ℤ, density (r-1) n t (1/2+(k:ℝ))) = modes r n t := by
  let f (k : ℤ) : ℂ := density (r-1) n t (1/2+(k:ℝ))
  have hnorm (h : ℕ) : 2*π*(1/2+(h:ℝ)) = (2*(h:ℝ)+1)*π := by ring
  have hpos (h : ℕ) : f h = (slice r h n : ℂ)*phase t (1/2+(h:ℝ)) := by
    simp only [f, density, Int.cast_natCast, hnorm, slice]
  have hneg (h : ℕ) : f (-(h+1:ℤ)) = (slice r h n : ℂ)*phase t (-(1/2+(h:ℝ))) := by
    have hh : 1/2+((-(h+1:ℤ):ℤ):ℝ) = -(1/2+(h:ℝ)) := by push_cast; ring
    simp only [f, density, hh, mul_neg, hnorm, moment_neg, slice]
  have hz (h : ℕ) (hh : h ∉ range (r/2)) : slice r h n = 0 := by
    have h₁ : r ≤ 2*h+1 := by simp only [Finset.mem_range] at hh; omega
    have h₂ : (((r-1:ℕ):ℝ)+1) = r := by rw [Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; ring
    apply moment_zero
    rw [h₂, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
    exact_mod_cast h₁
  have hp : HasSum (fun h : ℕ ↦ f h) (∑ h ∈ range (r/2), f h) :=
    hasSum_sum_of_ne_finset_zero (fun h hh ↦ by rw [hpos, hz h hh]; simp)
  have hm : HasSum (fun h : ℕ ↦ f (-(h+1:ℤ))) (∑ h ∈ range (r/2), f (-(h+1:ℤ))) :=
    hasSum_sum_of_ne_finset_zero (fun h hh ↦ by rw [hneg, hz h hh]; simp)
  change ∑' k, f k = _
  rw [modes, (hp.of_nat_of_neg_add_one hm).tsum_eq, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun h : ℕ ↦ f h + f (-(h+1:ℤ))) (r/2)]
  apply Finset.sum_congr rfl
  intro h _
  rw [hpos, hneg, ← mul_add, phase_pair]
  ring

/-- Poisson summation reduces the alternating bilateral sum to finitely
many odd slices. The boundary slices vanish even for `n = 0`. -/
theorem poisson (r n : ℕ) (hr : 2 ≤ r) (t : ℝ)
    (h : Summable (fun m : ℤ ↦ 𝓕 (density (r-1) n t) m)) :
    (∑' m : ℤ, (-1:ℂ)^m * 𝓕 (density (r-1) n t) m) = modes r n t := by
  have hdec : density (r-1) n t =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (-(2:ℝ))) :=
    (isBigO_zero _ _).congr' ((hasCompactSupport_iff_eventuallyEq.mp
      (compact_density (r-1) n t)).symm.filter_mono cocompact_le_coclosedCompact) .rfl
  have hc : Continuous (density (r-1) n t) := by
    unfold density
    exact (Complex.continuous_ofReal.comp ((continuous_moment (r-1) n).comp
      (show Continuous (fun s : ℝ ↦ 2*π*s) by fun_prop))).mul
      (by unfold phase; fun_prop)
  have hh (m : ℤ) : fourier m ((1/2:ℝ) : UnitAddCircle) = (-1:ℂ)^m := by
    rw [fourier_coe_apply]
    push_cast
    rw [show 2*(π:ℂ)*Complex.I*m*(1/2)/1 = m * (π*Complex.I) by ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have H := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc (b := 2) (by norm_num) hdec h (1/2)
  rw [← sampled r n hr t]
  simpa only [hh, mul_comm] using H.symm

end
end BinomialPowerSums.SignedFreedom.Odd
