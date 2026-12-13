import BinomialPowerSums.SeedOrder
import BinomialPowerSums.FranelDifferentialOrder
import BinomialPowerSums.ClassicalFranel
import BinomialPowerSums.OrdinaryOrders
import BinomialPowerSums.InhomogeneousExpansion

/-! # The minimal differential order of the ordinary cubic seed

Transfer an equation of the seed to the secondary Franel series. Its
inhomogeneous right hand side is rational, so at most one derivative is
lost. The known order three of the secondary series forces order at least
two for the seed.
-/

namespace BinomialPowerSums.Franel

open Filter Topology Finset Polynomial DifferentialBound

private theorem secondary_not_proportional :
    ¬∃ a : ℚ, ∀ᶠ n in atTop, secondary n = a * (ordinary 3 n : ℚ) := by
  rintro ⟨a, ha⟩
  have h : Tendsto (fun n : ℕ ↦ (secondary n : ℝ)/(ordinary 3 n : ℝ))
      atTop (𝓝 (a:ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [ha] with n hn
    rw [hn]
    push_cast
    have hn' : (ordinary 3 n : ℝ) ≠ 0 := by exact_mod_cast (ordinary_pos 3 n).ne'
    field_simp
  exact irrational_secondary_limit ⟨a,tendsto_nhds_unique h secondary_apery_limit⟩

private theorem secondary_backward {m : ℕ} (P : Fin (m+1) → ℚ[X])
    (h : CommonBasis.SolvesBackward P (fun n ↦ (ordinary 3 n:ℚ))) :
    CommonBasis.SolvesBackward P secondary := by
  let Q := fun i : Fin (m+1) ↦ (P i.rev).comp (X + C (m:ℚ))
  have he (f : ℕ → ℚ) (n : ℕ) :
      ∑ i, (P i).eval ((n+m:ℕ):ℚ) * f (n+m-i.val) =
      ∑ i, (Q i).eval (n:ℚ) * f (n+i.val) := by
    apply Fintype.sum_equiv Fin.revPerm _ _
    intro i
    have hi : n+m-i.val = n+i.rev.val := by
      rw [Fin.val_rev]
      have := i.isLt
      omega
    simp [Q, Fin.revPerm_apply, hi]
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hf : ∀ᶠ n : ℕ in atTop, ∑ i, (Q i).eval (n:ℚ) * (ordinary 3 (n+i.val) : ℚ) = 0 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (he (fun t ↦ (ordinary 3 t:ℚ)) n).symm.trans (hN _ (by omega))
  filter_upwards [eventually_ge_atTop m] with k hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [he secondary n]
  have hx := ordinary_reverse_transfer (by decide : 0 < 3) Q hf 1 (by decide) n
  simp only [secondary, ← mul_div_assoc, ← Finset.sum_div, hx, zero_div]

/-- The ordinary Franel series has least differential order two over ℚ(z). -/
theorem cubic_seed_least_differential_order :
    IsLeast {k | HasRationalOrderAtMost k (PowerSeries.mk fun n ↦ (ordinary 3 n:ℚ))} 2 := by
  classical
  refine ⟨TensorChains.ordinary_order_upper 3 (by decide), ?_⟩
  intro k hk
  let f := PowerSeries.mk fun n ↦ (ordinary 3 n:ℚ)
  have h : ∃ k, HasRationalOrderAtMost k f := ⟨k,hk⟩
  let d := Nat.find h
  have hmin : IsLeast {t | HasRationalOrderAtMost t f} d :=
    ⟨Nat.find_spec h, fun _ hh ↦ Nat.find_min' h hh⟩
  have hdk : d ≤ k := hmin.2 hk
  obtain ⟨L, ⟨hl,hL⟩,_⟩ := existsUnique_monic_of_least hmin
  have hL' : RationalOperatorAnnihilates L (PowerSeries.mk fun n ↦ (ordinary 3 n : ℚ)) := hL
  obtain ⟨z,hz⟩ := hL'.rationalOutput_of_tail (u := secondary) secondary_backward
  have hd := cubic_least_differential_order secondary (Eventually.of_forall secondary_step)
    secondary_not_proportional
  by_cases he : z = 0
  · have ha : RationalOperatorAnnihilates L (PowerSeries.mk secondary) := by
      change operatorValue L (PowerSeries.mk secondary) = 0
      rw [hz,he]
      exact map_zero _
    have hle : 3 ≤ d := hd.2 ⟨L,⟨Fin.last _,hl ▸ one_ne_zero⟩,ha⟩
    omega
  have hh := (logarithmicLift_last L z).trans hl
  have hle : 3 ≤ d+1 := hd.2 ⟨_,⟨Fin.last _,hh ▸ one_ne_zero⟩,logarithmicLift_annihilates hz he⟩
  omega

end BinomialPowerSums.Franel
