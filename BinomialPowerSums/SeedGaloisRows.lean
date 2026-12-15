import BinomialPowerSums.SeedJordanEuler
import BinomialPowerSums.ComplexSeedSimple

/-!
# Clearing the coefficients of an Euler relation

An arbitrary finite linear combination of Euler derivatives over ℂ(x)
has one polynomial Euler row after clearing a common denominator. The row
and denominator work on every input. We need this uniformity to transfer
a relation between the components of two solutions simultaneously.
-/

namespace BinomialPowerSums.SeedGalois

open Polynomial Finset FifthComplex SeedJordan SeedFactorialContinuation
  SeedJetEvaluation SeedScalarProductRankContinuation SeedJetCommon
  SeedPropagation QuarticJet.Frobenius
open scoped Differential RatFunc LaurentSeries PowerSeries nonZeroDivisors
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter logarithmAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective


theorem x_map : algebraMap K E RatFunc.X = coefficient QuarticJet.x := by
  change coefficient (algebraMap K L RatFunc.X) = _
  rw [← RatFunc.algebraMap_X]
  exact congrArg coefficient ((RatFunc.coe_coe X).symm.trans (by rw [Polynomial.coe_X]; rfl))

theorem bounded_iterate {f : LogSeries ℂ} (hf : Bounded f) (n : ℕ) :
    Bounded (delta^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.delta

theorem shift_evaluation {f : LogSeries ℂ} (hf : Bounded f) (n : ℕ) :
    Bounded (shift n f) ∧ realize (shift n f) =
      (coefficient QuarticJet.x)^n * realize f := by
  rw [← move_pow]
  induction n with
  | zero => simp [hf]
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,pow_succ',mul_assoc]
    exact ⟨ih.1.move,by rw [realize_move ih.1,ih.2]⟩
private theorem regroup {ι : Type} [Fintype ι] (P : ι → ℂ[X]) (k : ι → ℕ)
    (d : ℕ) (f : LogSeries ℂ) :
    applyOperator (fun j : Fin (d+1) => ∑ i, C ((P i).coeff j.val) * X^(k i)) f =
      ∑ i, ∑ j : Fin (d+1), (P i).coeff j.val • shift j.val (delta^[k i] f) := by
  have he (j : Fin (d+1)) (s : Finset ι) :
      eulerAction (∑ i ∈ s, C ((P i).coeff j.val) * X^(k i)) f =
        ∑ i ∈ s, (P i).coeff j.val • delta^[k i] f := by
    classical
    induction s using Finset.induction_on with
    | empty => funext n; simp [eulerAction,action]
    | @insert a t ha ih =>
      rw [sum_insert ha,sum_insert ha,← ih,← euler_monomial]
      funext n
      simp [eulerAction]
  rw [Finset.sum_comm]
  funext n
  simp only [applyOperator,he,Finset.sum_apply]
  apply sum_congr rfl
  intro j _
  by_cases h : j.val ≤ n <;> simp [shift,h,Finset.sum_apply]

private theorem coefficient_sum (p : ℂ[X]) (d : ℕ) (hd : p.natDegree ≤ d) :
    ∑ j : Fin (d+1), (algebraMap ℂ K (p.coeff j.val)) * RatFunc.X^j.val =
      algebraMap ℂ[X] K p := by
  have he : ∑ j ∈ range (d+1), C (p.coeff j)*X^j = p := by
    ext i
    by_cases hi : i ≤ d
    · simp [finsetSum_coeff,hi]
    · simp [finsetSum_coeff,hi,coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega)]
  conv_rhs => rw [← he, map_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => algebraMap ℂ K (p.coeff j)*RatFunc.X^j)]
  simp only [map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,RatFunc.algebraMap_eq_C]

theorem polynomial_relation {ι : Type} [Fintype ι] (P : ι → ℂ[X]) (k : ι → ℕ) :
    ∃ d, ∃ Q : Fin (d+1) → ℂ[X], ∀ f : LogSeries ℂ, Bounded f →
      Bounded (applyOperator Q f) ∧
      realize (applyOperator Q f) =
        ∑ i, algebraMap K E (algebraMap ℂ[X] K (P i)) * realize (delta^[k i] f) := by
  let d := univ.sup (fun i => (P i).natDegree)
  have hd (i) : (P i).natDegree ≤ d := le_sup (f:=fun i => (P i).natDegree) (mem_univ i)
  refine ⟨d,fun j => ∑ i,C ((P i).coeff j.val)*X^(k i),fun f hf => ?_⟩
  rw [regroup P k d]
  constructor
  · exact Bounded.sum _ (fun i _ => Bounded.sum _ (fun j _ =>
      (shift_evaluation (bounded_iterate hf (k i)) j.val).1.smul _))
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← coefficient_sum (P i) d (hd i),map_sum,map_sum,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul,(shift_evaluation (bounded_iterate hf (k i)) j.val).2,map_mul,map_pow,x_map,mul_assoc,Algebra.smul_def]
  congr 1
  change _ = coefficient (algebraMap K L (algebraMap ℂ K _))
  rw [RatFunc.algebraMap_eq_C,← RatFunc.algebraMap_C]
  change _ = coefficient (((C ((P i).coeff j.val) : K) : L))
  rw [← RatFunc.coe_coe,Polynomial.coe_C,PowerSeries.coe_C]
  rw [IsScalarTower.algebraMap_apply ℂ L E,LaurentSeries.algebraMap_apply]

theorem realize_iterate {f : LogSeries ℂ} (hf : Bounded f) (k : ℕ) :
    realize (delta^[k] f) = logEuler^[k] (realize f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      realize_delta (bounded_iterate hf k),ih]

theorem transfer_euler {f g : LogSeries ℂ} {W : Submodule ℂ (LogSeries ℂ)}
    (hf : Bounded f) (hg : Bounded g) (hc : CommonEquations f W) (hw : g ∈ W)
    {ι : Type} [Fintype ι] (R : ι → K) (k : ι → ℕ)
    (h : ∑ i, algebraMap K E (R i) * logEuler^[k i] (realize f) = 0) :
    ∑ i, algebraMap K E (R i) * logEuler^[k i] (realize g) = 0 := by
  obtain ⟨D,hD⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℂ[X]) R
  choose P hP using hD
  let c := algebraMap ℂ[X] K D.val
  have hn : algebraMap K E c ≠ 0 := (map_ne_zero_iff _ (algebraMap K E).injective).mpr
    ((map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr (nonZeroDivisors.ne_zero D.prop))
  have he (i) : algebraMap ℂ[X] K (P i) = c * R i := by
    simpa only [c,Algebra.smul_def] using hP i
  obtain ⟨d,Q,hQ⟩ := polynomial_relation P k
  have hz (v : LogSeries ℂ) (hv : Bounded v) :
      applyOperator Q v = 0 ↔ ∑ i,algebraMap K E (R i) * logEuler^[k i] (realize v) = 0 := by
    rw [← realize_zero_iff (hQ v hv).1,(hQ v hv).2]
    simp only [he,map_mul,mul_assoc,realize_iterate hv,← Finset.mul_sum,mul_eq_zero,
      hn,false_or]
  exact (hz g hg).mp (hc.forward Q ((hz f hf).mpr h) hw)

end
end BinomialPowerSums.SeedGalois
