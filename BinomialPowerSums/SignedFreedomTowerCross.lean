import BinomialPowerSums.SignedFreedomTowerStep
import BinomialPowerSums.CompanionBlocksSignedPairs

/-!
# The independent cancelling combination

At signed index `j ≥ 2`, two rows can be included before their
terminal indices. Their cancelling combination is fixed by the
operation of weight `2j−1`. It still exhibits a jump of weight
`2j−2`, above the allowed weight of all earlier rows.
-/

namespace BinomialPowerSums.SignedFreedom.Tower

open PowerSeries PrimeJet CompanionJets Coincident HarmonicDigits SignedHarmonicDigits
open SignedPrescribed WeightedHalfPrimeBlocks
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "E" => field seeds
local notation "L" => LaurentSeries ℂ

variable {ι κ ν : Type*}

open Filter SharedPrime Companions

/-- The safe interval of the weighted operation controls every fixed
window around the first signed exception. -/
theorem supported_of_first {m : ℕ} {x y : ℚ⟦X⟧} (h : First m x y) :
    Supported HalfBlocks.edge m (rationalLift x) := by
  refine ⟨x,?_,rfl⟩
  intro d
  filter_upwards [h.safe,eventually_gt_atTop (6*d+12)] with p hsafe hlarge hp _ n hn
  let : Fact p.Prime := ⟨hp⟩
  have hidx : n ≤ (p+1)/2+d := hn
  rw [allowance]
  split
  next hbefore =>
    have hb : 3*n ≤ 2*((p+1)/2) := hbefore
    have hnorm := (hsafe hp).1 n (by unfold HalfBlocks.m; omega)
    have hsmall : padicNorm p ((p:ℚ)^1 * coeff n x) < 1 := by
      rw [pow_one,padicNorm.mul]
      exact (mul_le_of_le_one_right (padicNorm.nonneg _) hnorm).trans_lt
        (padicNorm.padicNorm_p_lt_one hp.one_lt)
    exact Nat.le_of_lt_succ ((HalfBlocks.scale_lt_iff hp (by decide : 0<1) _).mp hsmall)
  next =>
    have hnorm := (hsafe hp).2 n (by unfold HalfBlocks.m; omega)
    rw [padicNorm.mul,scale_norm hp] at hnorm
    have hsmall : padicNorm p ((p:ℚ)^(m+1) * coeff n x) < 1 := by
      have hw (u : ℕ) : padicNorm p ((p:ℚ)^u) = ((p:ℚ)^u)⁻¹ := by
        induction u with
        | zero => simp
        | succ u ih => rw [pow_succ,padicNorm.mul,ih,padicNorm.padicNorm_p_of_prime,mul_inv]
      rw [pow_succ',mul_assoc,padicNorm.mul,padicNorm.mul,hw]
      exact (mul_le_of_le_one_right (padicNorm.nonneg _) hnorm).trans_lt
        (padicNorm.padicNorm_p_lt_one hp.one_lt)
    exact Nat.le_of_lt_succ ((HalfBlocks.scale_lt_iff hp (Nat.succ_pos m) _).mp hsmall)

private theorem row_first {s j : ℕ} (hs : 3 ≤ s) (hj : 2 ≤ j) :
    First (2*j-1) (HalfBlocks.row s j)
      (C (HalfBlocks.amp s j)*(X * HalfBlocks.H s)) := by
  have hX : First (2*j-1) X 0 := by
    apply First.const (by omega)
    apply of_integral
    intro n
    rw [coeff_X]
    split
    · exact ⟨1,by simp⟩
    · exact ⟨0,by simp⟩
  have h := (shifted_first s j (by omega) (by omega)).mul hX
  rw [shifted_row_eq s j (by omega),mul_zero,add_zero] at h
  convert h using 1
  ring

theorem cross_fixed {s t j : ℕ} (hs : 3 ≤ s) (hst : s < t) (hj : 2 ≤ j) :
    First (2*j-1) (HalfBlocks.cross s t j) 0 := by
  have h (u) : First (2*j-1) (HalfBlocks.H u) 0 :=
    (First.of_half (HalfBlocks.odd_first u)).raise (by omega)
  have hmul (s t : ℕ) (hs : 3 ≤ s) := (First.rational_constant
    (by omega : 0 < 2*j-1) (HalfBlocks.amp t j)).mul ((row_first hs hj).mul (h t))
  rw [HalfBlocks.cross]
  convert (hmul s t hs).sub (hmul t s (by omega)) using 1
  ring

theorem adjoin_cross {s t j : ℕ} (hs : 3 ≤ s) (hst : s < t) (hj : 2 ≤ j)
    (hw : j < (s+1)/2) (v : ν → L)
    (hv : ∀ i,Supported HalfBlocks.edge (2*j-3) (v i))
    (hi : AlgebraicIndependent E v) :
    AlgebraicIndependent E (fun o : Option ν => o.elim
      (rationalLift (HalfBlocks.cross s t j)) v) := by
  apply (hi.option_iff_transcendental _).mpr
  apply over_adjoin
  apply (HalfBlocks.cross_jump hs hst hj hw
    (HalfBlocks.has_slope _ _ (by omega) (by omega))
    (HalfBlocks.has_slope _ _ (by omega) (by omega))).over_field
    (tendsto_front _)
  rintro z (hz|⟨i,rfl⟩)
  · exact seeds_uniform _ _ _ hz
  · exact hv i

end
end BinomialPowerSums.SignedFreedom.Tower
