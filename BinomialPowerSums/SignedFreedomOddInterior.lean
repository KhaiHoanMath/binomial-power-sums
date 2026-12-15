import BinomialPowerSums.FourierSlices

/-!
# Interior values of the principal alternating slice

The boundary of the angular box has zero kernel. On a positive
dimensional slice, interpolation from that boundary to the equal-angle
tuple therefore realizes every intermediate positive value in the interior.
-/

namespace BinomialPowerSums.SignedFreedom

open Real Set Finset FourierSlices

private theorem kernel_interior {d : ℕ} (s : ℝ) (x : Fin d → ℝ)
    (hx : 0 < sliceKernel d s x) : x ∈ interior (angleBox d) := by
  let U := Set.univ.pi (fun _ : Fin d ↦ Ioo (-π) π)
  have hU : IsOpen U := isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo)
  apply interior_maximal (fun y hy i hi ↦ Ioo_subset_Icc_self (hy i hi) : U ⊆ angleBox d) hU
  intro i _
  have hz : cosineWindow (x i) ≠ 0 := by
    intro he
    apply hx.ne'
    rw [sliceKernel, Finset.prod_eq_zero (mem_univ i.succ)
      (show cosineWindow (angles s x i.succ) = 0 from he),zero_pow two_ne_zero]
  constructor
  · by_contra! h
    apply hz
    simp [cosineWindow, min_eq_right (by linarith [pi_pos] : x i ≤ π), max_eq_left h, neg_div]
  · by_contra! h
    apply hz
    simp [cosineWindow, min_eq_left h, max_eq_right (by linarith [pi_pos] : -π ≤ π)]

/-- All positive levels below the maximum are attained inside the angular box. -/
theorem slice_interior {d : ℕ} (hd : 0 < d) (t : ℝ) (ht : 0 < t) (hlt : t < slicePeak d Real.pi) :
    ∃ x ∈ interior (angleBox d), sliceKernel d Real.pi x = t := by
  let x₀ : Fin d → ℝ := fun _ ↦ π
  let x₁ : Fin d → ℝ := fun _ ↦ π/(d+1)
  have h₀ : sliceKernel d π x₀ = 0 := by
    have hz : cosineWindow π = 0 := by
      simp [cosineWindow,max_eq_right (by linarith [pi_pos] : -π ≤ π)]
    rw [sliceKernel, Finset.prod_eq_zero (mem_univ (Fin.succ (⟨0,hd⟩ : Fin d)))
      (show cosineWindow (angles π x₀ (Fin.succ (⟨0,hd⟩ : Fin d))) = 0 from hz),zero_pow two_ne_zero]
  have h₁ : sliceKernel d π x₁ = slicePeak d π := by
    apply sliceKernel_center
    rw [abs_of_pos pi_pos, add_mul, one_mul]
    exact lt_add_of_pos_left _ (by positivity)
  obtain ⟨x,hx⟩ := intermediate_value_univ x₀ x₁ (continuous_sliceKernel d π)
    (show t ∈ Icc (sliceKernel d π x₀) (sliceKernel d π x₁) by rw [h₀,h₁]; exact ⟨ht.le,hlt.le⟩)
  exact ⟨x,kernel_interior _ _ (hx.symm ▸ ht),hx⟩

end BinomialPowerSums.SignedFreedom
