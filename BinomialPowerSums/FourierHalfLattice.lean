import BinomialPowerSums.SlicePoissonSupport

/-! Pairing the half-integer Fourier samples of the cosine convolution. -/

noncomputable section

open Finset Set MeasureTheory Real

namespace BinomialPowerSums.FourierSlices

@[simp] theorem cosineWindow_neg (t : ℝ) : cosineWindow (-t) = cosineWindow t := by
  have h : max (-π) (min π (-t)) = - max (-π) (min π t) := by
    simp only [max_def, min_def]
    split_ifs <;> linarith [Real.pi_pos]
  simp [cosineWindow, h, neg_div]

@[simp] theorem sliceKernel_neg (d : ℕ) (s : ℝ) (x : Fin d → ℝ) :
    sliceKernel d (-s) (-x) = sliceKernel d s x := by
  have h (i : Fin (d+1)) : angles (-s) (-x) i = -(angles s x i) := by
    refine Fin.cases ?_ (fun _ ↦ rfl) i
    simp [angles, sub_eq_add_neg, add_comm]
  simp only [sliceKernel, h, cosineWindow_neg]

/-- Reflecting every angle through zero preserves the slice integral. -/
@[simp] theorem sliceIntegral_neg (d : ℕ) (s : ℝ) (n : ℕ) :
    sliceIntegral d (-s) n = sliceIntegral d s n := by
  have hb : Neg.neg ⁻¹' angleBox d = angleBox d := by
    ext x
    change (∀ i ∈ (Set.univ : Set (Fin d)), -x i ∈ Set.Icc (-π) π) ↔
      (∀ i ∈ (Set.univ : Set (Fin d)), x i ∈ Set.Icc (-π) π)
    simp only [Set.mem_univ, forall_const, Set.mem_Icc]
    constructor <;> intro h i <;> specialize h i <;> constructor <;> linarith [h.1, h.2]
  have hi := (Measure.measurePreserving_neg (volume : Measure (Fin d → ℝ))).setIntegral_preimage_emb
    (MeasurableEquiv.neg (Fin d → ℝ)).measurableEmbedding (fun x ↦ sliceKernel d (-s) x ^ n)
    (angleBox d)
  rw [hb] at hi
  simpa only [sliceIntegral, sliceKernel_neg] using congrArg (((2*π)^d)⁻¹ * ·) hi.symm

end BinomialPowerSums.FourierSlices

namespace BinomialPowerSums.FourierPeriodization

open FourierSlices FourierBeta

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

/-- Folding negative half-integers onto positive half-integers and pairing conjugate phases. -/
theorem slices_half_lattice (r n : ℕ) (hr : 2 ≤ r) (hn : 0 < n) (t : ℝ) :
    (∑' k : ℤ, (sliceIntegral (r-1) (2*π*(1/2+(k:ℝ))) n : ℂ) * phase t (1/2+(k:ℝ))) =
      2*∑ h : Fin (r/2), (oddSlice r h.val n : ℂ)*Real.cos ((2*(h.val:ℝ)+1)*π*t) := by
  let f (k : ℤ) : ℂ := (sliceIntegral (r-1) (2*π*(1/2+(k:ℝ))) n : ℂ) * phase t (1/2+(k:ℝ))
  have hnorm (h : ℕ) : 2*π*(1/2+(h:ℝ)) = (2*(h:ℝ)+1)*π := by ring
  have hpos (h : ℕ) : f h = (oddSlice r h n : ℂ)*phase t (1/2+(h:ℝ)) := by
    simp only [f, Int.cast_natCast, hnorm, oddSlice]
  have hneg (h : ℕ) : f (-(h+1:ℤ)) = (oddSlice r h n : ℂ)*phase t (-(1/2+(h:ℝ))) := by
    have hh : 1/2+((-(h+1:ℤ):ℤ):ℝ) = -(1/2+(h:ℝ)) := by push_cast; ring
    simp only [f, hh, mul_neg, hnorm, sliceIntegral_neg, oddSlice]
  have hz (h : ℕ) (hh : h ∉ range (r/2)) : oddSlice r h n = 0 := by
    have h₁ : r ≤ 2*h+1 := by simp only [Finset.mem_range] at hh; omega
    have h₂ : (((r-1:ℕ):ℝ)+1) = r := by rw [Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; ring
    apply sliceIntegral_eq_zero_of_le_abs _ _ hn
    rw [h₂, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
    exact_mod_cast h₁
  have hp : HasSum (fun h : ℕ ↦ f h) (∑ h ∈ range (r/2), f h) :=
    hasSum_sum_of_ne_finset_zero (fun h hh ↦ by rw [hpos, hz h hh]; simp)
  have hm : HasSum (fun h : ℕ ↦ f (-(h+1:ℤ))) (∑ h ∈ range (r/2), f (-(h+1:ℤ))) :=
    hasSum_sum_of_ne_finset_zero (fun h hh ↦ by rw [hneg, hz h hh]; simp)
  change ∑' k, f k = _
  rw [(hp.of_nat_of_neg_add_one hm).tsum_eq, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun h : ℕ ↦ f h + f (-(h+1:ℤ))) (r/2)]
  apply Finset.sum_congr rfl
  intro h _
  rw [hpos, hneg, ← mul_add, phase_pair]
  ring

end BinomialPowerSums.FourierPeriodization
