import BinomialPowerSums.ChainDimensions
import BinomialPowerSums.TensorChainsSystem
import BinomialPowerSums.ReducedSystem

namespace BinomialPowerSums.TensorChains

open Module DifferentialBound
noncomputable section

theorem rank_ordinary (K : Type*) [Field K] [CharZero K] (r : ℕ) :
    finrank K (Submodule.map (lower K r ^ r) (symmetric K r)) = (r+1)^2/8 :=
  (rank_symmetric K r).trans (ChainDimensions.symmetric_sum r)

theorem rank_alternating (K : Type*) [Field K] [CharZero K] (r : ℕ) :
    finrank K (LinearMap.range (lower K r ^ r)) = r^2/4 :=
  (rank_full K r).trans (ChainDimensions.tensor_sum r)

private theorem wrap_clip (ε : ℚ) (r : ℕ) [NeZero r] (v : Space ℚ r) :
    wrap ε r (clip ℚ r v) = wrap ε r v := by
  ext a b
  simp [wrap, clip_apply, b.isLt, a.isLt]

theorem moments_order (ε : ℚ) (r : ℕ) [NeZero r] (hr : 2 ≤ r)
    (S : Submodule ℚ (Space ℚ r)) (hw : ∀ n, reduced ε r n ∈ S) :
    HasRationalOrderAtMost (finrank ℚ S) (PowerSeries.mk fun n ↦ moments ε r n 0 0) := by
  let f : Dual ℚ (Space ℚ r) :=
    { toFun := fun v ↦ v 0 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let U := fun n ↦ clip ℚ r (moments ε r n)
  have hs : seriesOf U f = PowerSeries.mk fun n ↦ moments ε r n 0 0 := by
    ext n
    simp [seriesOf, U, f, clip_apply, show 0 < r by omega]
  rw [← hs]
  refine order_of_closed_system (reduced ε r) U (transfer ε r) (lower ℚ r)
    ((lower ℚ r ^ r) * wrap ε r) S hw ?_ ?_ (fun n ↦ reduced_transfer ε r n hr) ?_ f
  · exact (clip_range _ (reduced_mem_range ε r 0 hr)).symm
  · rw [reduced, moments_zero, lower_bottom]
  · intro n
    rw [End.mul_apply]
    unfold U
    rw [wrap_clip]
    exact reduced_step ε r n


/-- The upper bound of Theorem 9.1 for the ordinary seed. -/
theorem ordinary_order_upper (r : ℕ) (hr : 2 ≤ r) :
    HasRationalOrderAtMost ((r+1)^2/8) (PowerSeries.mk fun n ↦ (ordinary r n : ℚ)) := by
  let _ : NeZero r := ⟨by omega⟩
  have h := moments_order 1 r hr _ (fun n => reduced_mem_symmetric_image ℚ r n hr)
  simpa only [rank_ordinary, ordinary_entry] using h

/-- The upper bound of Theorem 9.1 for the alternating seed in the x-variable
after the pullback z = -x². -/
theorem signed_order_upper (r : ℕ) (hr : 2 ≤ r) :
    HasRationalOrderAtMost (r^2/4) (PowerSeries.mk fun n ↦
      if Even n then (-1:ℚ)^(n/2) * (alternating r (n/2) : ℚ) else 0) := by
  let _ : NeZero r := ⟨by omega⟩
  have h := moments_order (-1) r hr _ (fun n => reduced_mem_range (-1:ℚ) r n hr)
  have he (n : ℕ) : moments (-1:ℚ) r n 0 0 =
      if Even n then (-1:ℚ)^(n/2) * (alternating r (n/2) : ℚ) else 0 := by
    split
    next hn =>
      rw [Nat.even_iff] at hn
      exact (congrArg (fun k => moments (-1:ℚ) r k 0 0) (show n = 2*(n/2) by omega)).trans
        (alternating_even_entry ℚ r _)
    next hn =>
      rw [Nat.even_iff] at hn
      exact (congrArg (fun k => moments (-1:ℚ) r k 0 0) (show n = 2*(n/2)+1 by omega)).trans
        (alternating_odd_entry ℚ r _)
  simpa only [rank_alternating, he] using h

end
end BinomialPowerSums.TensorChains
