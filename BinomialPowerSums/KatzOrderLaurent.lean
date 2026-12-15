import BinomialPowerSums.KatzOrderAtlas
import BinomialPowerSums.KatzCoherentAction

/-!
# Homogeneous Laurent monomials in coordinate ratios

In any chart one may choose a nonvanishing coordinate as denominator.
A negative exponent is permitted only for an invertible ratio. The
zero total degree condition makes the value independent of this choice
even over rings with zero divisors and nilpotents.
-/

namespace BinomialPowerSums.KatzOrder

open GeometricObstruction.Ramified.Arithmetic PeriodSubquotient RelativePeriodAlgebra
open Filter
open scoped Differential Classical
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 10000
local notation "K" => RatFunc ℚ


open Finset KatzCoherent
namespace ProjectiveAtlas

variable {σ : Type} [Fintype σ] [LinearOrder σ] (P : ProjectiveAtlas σ)
  {U V W : Finset σ} {i j : σ} {s : Finset K} {a b : σ → ℤ}

private def pos (a : σ → ℤ) (i : σ) : ℕ := (a i).toNat

private def power (hi : i ∈ U) (v : σ → ℕ) : P.A U :=
  ∏ j, P.X U i hi j ^ v j

private def inverse (_hi : i ∈ U) (j : σ) : P.A U :=
  if hj : j ∈ U then P.X U j hj i else 1

private def value (hi : i ∈ U) (a : σ → ℤ) : P.A U :=
  P.power hi (pos a) * ∏ j, (P.inverse hi j)^pos (-a) j

private theorem power_add (hi : i ∈ U) (v w : σ → ℕ) :
    P.power hi (v+w) = P.power hi v * P.power hi w := by
  simp only [power,Pi.add_apply,pow_add,prod_mul_distrib]

private theorem value_denom (hi : i ∈ U) (ha : Admissible U a) :
    P.value hi a * P.power hi (pos (-a)) = P.power hi (pos a) := by
  unfold value
  rw [mul_assoc]
  suffices (∏ j, P.inverse hi j ^ pos (-a) j) * P.power hi (pos (-a)) = 1 by
    rw [this,mul_one]
  unfold power
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro j _
  by_cases hj : j ∈ U
  · rw [← mul_pow,inverse,dif_pos hj,P.mul,P.self,one_pow]
  · have he : pos (-a) j = 0 := Int.toNat_eq_zero.mpr (neg_nonpos.mpr (ha.2 j hj))
    rw [he,pow_zero,pow_zero,mul_one]

private theorem unit_denom (hi : i ∈ U) (ha : Admissible U a) :
    IsUnit (P.power hi (pos (-a))) := by
  unfold power
  apply IsUnit.prod_iff.mpr
  intro j _
  by_cases hj : j ∈ U
  · exact (isUnit_iff_exists_inv.mpr ⟨_,(P.mul hi hj i).trans (P.self hi)⟩).pow _
  · have he : pos (-a) j = 0 := Int.toNat_eq_zero.mpr (neg_nonpos.mpr (ha.2 j hj))
    rw [he,pow_zero]
    exact isUnit_one

private theorem compare_power (hi : i ∈ U) (hj : j ∈ U) (v : σ → ℕ) :
    P.power hi v = P.X U i hi j ^ (∑ k, v k) * P.power hj v := by
  unfold power
  rw [← prod_pow_eq_pow_sum,← prod_mul_distrib]
  exact prod_congr rfl fun k _ => by rw [← mul_pow,P.mul]

private theorem value_indep (hi : i ∈ U) (hj : j ∈ U) (ha : Admissible U a) :
    P.value hi a = P.value hj a := by
  have he : (∑ k, pos a k) = ∑ k, pos (-a) k := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_sum,Nat.cast_sum,← sub_eq_zero,← sum_sub_distrib,← ha.1]
    exact sum_congr rfl fun k _ => by simp only [pos,Pi.neg_apply]; omega
  apply (P.unit_denom hi ha).mul_right_cancel
  rw [P.value_denom hi ha,P.compare_power hi hj,P.compare_power hi hj,he,
    mul_left_comm (P.value hj a),P.value_denom hj ha]

private theorem value_add (hi : i ∈ U) (ha : Admissible U a) (hb : Admissible U b) :
    P.value hi (a+b) = P.value hi a * P.value hi b := by
  have he : pos (a+b) + (pos (-a) + pos (-b)) = pos a + pos b + pos (-(a+b)) := by
    funext j
    simp only [pos,Pi.add_apply,Pi.neg_apply]
    omega
  apply ((P.unit_denom hi ha).mul (P.unit_denom hi hb)).mul_right_cancel
  apply (P.unit_denom hi (ha.add hb)).mul_right_cancel
  rw [mul_right_comm (P.value hi (a+b)),P.value_denom hi (ha.add hb),
    mul_mul_mul_comm (P.value hi a),P.value_denom hi ha,P.value_denom hi hb,
    ← P.power_add,← P.power_add,← P.power_add,← P.power_add,he]

private theorem res_value (h : U ⊆ V) (hi : i ∈ U) (ha : Admissible U a) :
    P.res h (P.value hi a) = P.value (h hi) a := by
  have hp (v : σ → ℕ) : P.res h (P.power hi v) = P.power (h hi) v := by
    simp only [power,map_prod,map_pow,P.natural]
  apply (P.unit_denom (h hi) (ha.mono h)).mul_right_cancel
  rw [P.value_denom _ (ha.mono h),← hp,← hp,← map_mul,P.value_denom hi ha]

private theorem power_single (hi : i ∈ U) (j : σ) :
    P.power hi (Pi.single j 1) = P.X U i hi j := by
  unfold power
  rw [prod_eq_single j]
  · rw [Pi.single_eq_same,pow_one]
  · intro k _ hk; rw [Pi.single_eq_of_ne hk,pow_zero]
  · exact fun h => (h (mem_univ _)).elim

/-- Evaluation of a weight in degree zero. The empty open label will
be used only with zero modules. -/
def evaluate (U : Finset σ) (a : σ → ℤ) : P.A U :=
  if h : U.Nonempty then P.value h.choose_spec a else 1

private theorem evaluate_eq (hi : i ∈ U) (ha : Admissible U a) :
    P.evaluate U a = P.value hi a := by
  unfold evaluate
  rw [dif_pos (show U.Nonempty from ⟨i,hi⟩)]
  exact P.value_indep _ _ ha

theorem evaluate_mem (s : Finset K) (U : Finset σ) (a : σ → ℤ) :
    P.evaluate U a ∈ chart s (P.coordinates U) := by
  unfold evaluate
  split
  · apply mul_mem
    · exact prod_mem fun j _ => pow_mem (coord (P.X_mem _ j)) _
    · apply prod_mem
      intro j _
      apply pow_mem
      unfold inverse
      split
      · exact coord (P.X_mem _ _)
      · exact one_mem _
  · exact one_mem _

theorem evaluate_zero (U : Finset σ) : P.evaluate U 0 = 1 := by
  unfold evaluate
  split <;> simp [value,power,pos]

theorem evaluate_add (ha : Admissible U a) (hb : Admissible U b) :
    P.evaluate U (a+b) = P.evaluate U a * P.evaluate U b := by
  by_cases h : U.Nonempty
  · rw [P.evaluate_eq h.choose_spec (ha.add hb),P.evaluate_eq h.choose_spec ha,
      P.evaluate_eq h.choose_spec hb,P.value_add _ ha hb]
  · simp [evaluate,h]

theorem res_evaluate (h : U ⊆ V) (hu : U.Nonempty) (ha : Admissible U a) :
    P.res h (P.evaluate U a) = P.evaluate V a := by
  obtain ⟨i,hi⟩ := hu
  rw [P.evaluate_eq hi ha,P.evaluate_eq (h hi) (ha.mono h),P.res_value _ hi ha]

theorem evaluate_ratio (hi : i ∈ U) (j : σ) :
    P.evaluate U (ratio i j) = P.X U i hi j := by
  have ha := admissible_ratio hi j
  rw [P.evaluate_eq hi ha]
  apply (P.unit_denom hi ha).mul_right_cancel
  rw [P.value_denom hi ha]
  have he : pos (ratio i j) + Pi.single i 1 = Pi.single j 1 + pos (-(ratio i j)) := by
    funext k
    simp only [pos,ratio,Pi.add_apply,Pi.neg_apply,Pi.sub_apply,Pi.single_apply]
    split_ifs <;> decide
  have he' := congrArg (P.power hi) he
  rwa [P.power_add,P.power_add,P.power_single,P.power_single,P.self,mul_one] at he'

theorem evaluate_pow (hi : i ∈ U) (j : σ) (m : ℕ) :
    P.evaluate U (m • ratio i j) = (P.X U i hi j)^m := by
  induction m with
  | zero => rw [zero_smul,P.evaluate_zero,pow_zero]
  | succ m ih =>
    rw [succ_nsmul,P.evaluate_add ((admissible_ratio hi j).nsmul _) (admissible_ratio hi j),
      ih,P.evaluate_ratio hi,pow_succ]

end ProjectiveAtlas
end
end BinomialPowerSums.KatzOrder
