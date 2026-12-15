import BinomialPowerSums.SeedJetFullKernel
import BinomialPowerSums.SeedMixtureBlocks

/-!
# Clearing Laurent poles without introducing spurious solutions

If a nonzero Euler equation of order at most d kills zⁿ times an
ordinary seed of rank d, its entire logarithmic Taylor kernel is the
zⁿ-shift of the restored product space. This follows from the shift
identity and the dimension bound, even if several initial rows vanish.
It allows one to classify Laurent-valued horizontal maps with no
assumption of holomorphy.
-/

namespace BinomialPowerSums.SeedMixture

open Polynomial SeedFactorialContinuation SeedJetEvaluation SeedPropagation
  SeedScalarTaylorContinuation SeedScalarProductRankContinuation SeedIndicialBound
  PeriodSubquotient CompanionJets
open scoped RatFunc LaurentSeries Differential PowerSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

section
variable {k : Type*} [Field k] {d : ℕ}

private theorem shift_injective (n : ℕ) : Function.Injective (@shift k _ n) := by
  intro f g h
  funext j
  simpa [shift] using congrFun h (j+n)

theorem shift_operator (Q : Fin (d+1) → k[X]) (n : ℕ) (f : LogSeries k) :
    applyOperator Q (shift n f) =
      shift n (applyOperator (fun i => (Q i).comp (X+C (n:k))) f) := by
  rw [as_sum,as_sum,shift_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : eulerAction 1 f = f := by funext j; simp [eulerAction,action]
  have h := euler_shift (Q i) 1 i.val n f
  rw [h1,mul_one] at h
  rw [h]
  funext j
  by_cases hj : i.val + n ≤ j
  · simp [shift,hj,show n ≤ j by omega,show i.val ≤ j-n by omega,
      show j-n-i.val = j-(i.val+n) by omega]
  · by_cases hn : n ≤ j
    · simp [shift,hj,hn,show ¬i.val ≤ j-n by omega]
    · simp [shift,hj,hn]

variable [CharZero k]

theorem shifted_kernel {u : LogSeries k} {W : Submodule k (LogSeries k)}
    (hu : CommonEquations u W) {m : ℕ} (hm : Module.finrank k W = m)
    (Q : Fin (d+1) → k[X]) (hne : Q ≠ 0) (ho : ∀ i, (Q i).natDegree ≤ m)
    (n : ℕ) (h : applyOperator Q (shift n u) = 0) :
    ∀ v ∈ solutionSpace Q, ∃ w ∈ W, shift n w = v := by
  let T : W →ₗ[k] LogSeries k := (move ^ n : Module.End k (LogSeries k)).comp W.subtype
  have hT (w : W) : T w = shift n w.val := move_pow n _
  have hi : Function.Injective T := by
    intro x y he
    rw [hT,hT] at he
    exact Subtype.ext (shift_injective n he)
  have hs : shift n (0 : LogSeries k) = 0 := by funext j; simp [shift]
  rw [shift_operator] at h
  have hinc : LinearMap.range T ≤ solutionSpace Q := by
    rintro _ ⟨w,rfl⟩
    rw [hT,mem_solutionSpace,shift_operator]
    have hw := hu.forward _ (shift_injective n (h.trans hs.symm)) w.prop
    rw [mem_solutionSpace] at hw
    rw [hw,hs]
  have he := SeedIndicialBound.eq_of_le hne ho hinc
    ((LinearMap.finrank_range_of_inj hi).trans hm)
  rw [← he]
  rintro _ ⟨w,rfl⟩
  exact ⟨_,w.prop,(hT w).symm⟩

end

def shifted (n : ℕ) (u : ℕ → ℂ) (j : ℕ) : ℂ :=
  if n ≤ j then u (j-n) else 0

theorem constant_shift (n : ℕ) (u : ℕ → ℂ) :
    constantSeries (shifted n u) = shift n (constantSeries u) := by
  funext j
  by_cases h : n ≤ j <;> simp [shifted,shift,h]

theorem shifted_jet (n : ℕ) (u : ℕ → ℂ) :
    ComplexSeed.jet (shifted n u) 0 = (RatFunc.X : K)^n • ComplexSeed.jet u 0 := by
  have he : PowerSeries.mk (shifted n u) = PowerSeries.X^n * PowerSeries.mk u := by
    ext j
    rw [PowerSeries.coeff_mk,PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_mk]
    rfl
  have hx : (HahnSeries.ofPowerSeries ℤ ℂ) PowerSeries.X =
      algebraMap K L RatFunc.X := by
    simp
  simp only [ComplexSeed.jet,Function.iterate_zero_apply,he,Algebra.smul_def,map_mul,map_pow,hx]

/-- Shifting by a sufficiently large power of the parameter clears all
poles of a Laurent series. -/
theorem laurent_shift (x : L) :
    ∃ n : ℕ, ∃ u : ℕ → ℂ, ComplexSeed.jet u 0 = (RatFunc.X : K)^n • x := by
  let n := (-x.order).toNat
  let m := x.order.toNat
  let p : ℂ⟦X⟧ := PowerSeries.X^m * x.powerSeriesPart
  have hp : PowerSeries.mk (fun j => PowerSeries.coeff j p) = p := by ext; simp
  have hx : algebraMap K L RatFunc.X = (HahnSeries.ofPowerSeries ℤ ℂ) PowerSeries.X := by
    simp
  refine ⟨n,fun j => PowerSeries.coeff j p,?_⟩
  rw [ComplexSeed.jet,Function.iterate_zero_apply,hp,Algebra.smul_def,map_pow,hx,← map_pow]
  change (HahnSeries.ofPowerSeries ℤ ℂ) (PowerSeries.X^m * x.powerSeriesPart) = _
  rw [map_mul,HahnSeries.ofPowerSeries_X_pow,HahnSeries.ofPowerSeries_X_pow]
  conv => rhs; arg 2; rw [← x.single_order_mul_powerSeriesPart]
  rw [← mul_assoc,HahnSeries.single_mul_single,one_mul,show (n : ℤ) + x.order = m by
    unfold n m
    omega]

end
end BinomialPowerSums.SeedMixture
