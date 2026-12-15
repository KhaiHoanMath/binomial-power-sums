import BinomialPowerSums.GeometricObstructionSeeds
import BinomialPowerSums.SeedPropagationFactors

/-! # Comparing the two formal logarithmic models

A coefficientwise logarithmic Taylor series with bounded logarithmic
degree defines a polynomial in the logarithm over the Laurent field.
This comparison intertwines the coefficient variable and the falling
factorials in the Euler operator, including all initial rows.
-/

namespace BinomialPowerSums.GeometricObstruction

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open DifferentialBound DifferentialEquation HarmonicPeriods Polynomial
open SeedFactorialContinuation SeedJetEvaluation
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra logBaseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
local notation "incQ" => (algebraMap ℚ[X] QK)
local notation "D" => polynomialConnection
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

/-- The Taylor coefficients of a polynomial in the logarithm with no
negative Laurent powers. -/
def Expansion (p : L[X]) (f : LogSeries ℚ) : Prop :=
  ∀ (n : ℤ) (i : ℕ), (p.coeff i).coeff n =
    if n < 0 then 0 else ((f n.toNat).coeff i : ℂ)

variable {p q : L[X]} {f g : LogSeries ℚ}

theorem Expansion.nat (h : Expansion p f) (n i : ℕ) :
    (p.coeff i).coeff n = ((f n).coeff i : ℂ) := by simpa [show ¬ (n:ℤ) < 0 by omega] using h n i

theorem Expansion.zero_iff (h : Expansion p f) : p = 0 ↔ f = 0 := by
  constructor
  · rintro rfl
    funext n
    ext i
    simpa using (h.nat n i).symm
  · rintro rfl
    ext i n
    simp [h n i]

theorem Expansion.exists_of_bound {k : ℕ} (hf : ∀ n i, k ≤ i → (f n).coeff i = 0) :
    ∃ p, Expansion p f := by
  let a : ℕ → L := fun i => emb (PowerSeries.mk fun n => ((f n).coeff i : ℂ))
  refine ⟨∑ i ∈ Finset.range k, C (a i) * X ^ i, fun n i => ?_⟩
  by_cases hi : i < k
  · have he : (∑ j ∈ Finset.range k, C (a j) * X ^ j).coeff i = a i := by
      simp [finsetSum_coeff,hi]
    rw [he]
    change ((PowerSeries.mk (fun m => ((f m).coeff i : ℂ)) : ℂ⟦X⟧) : L).coeff n = _
    rw [PowerSeries.coeff_coe,PowerSeries.coeff_mk]
    split
    · rfl
    · rw [show n.natAbs = n.toNat by omega]
  · simp [finsetSum_coeff,hi,hf _ i (by omega : k ≤ i)]

theorem Expansion.add (hp : Expansion p f) (hq : Expansion q g) :
    Expansion (p+q) (f+g) := by
  intro n i
  simp only [coeff_add,HahnSeries.coeff_add,hp n i,hq n i,Pi.add_apply,Rat.cast_add]
  split <;> simp

theorem Expansion.sum {ι : Type} {a : ι → L[X]} {b : ι → LogSeries ℚ}
    (t : Finset ι) (h : ∀ i, Expansion (a i) (b i)) :
    Expansion (∑ i ∈ t, a i) (∑ i ∈ t, b i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [Expansion]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

theorem Expansion.rat (h : Expansion p f) (a : ℚ) :
    Expansion ((a : QK) • p) (a • f) := by
  intro n i
  have hr : algebraMap QK L (a : QK) = algebraMap ℂ L (a : ℂ) := by
    rw [map_ratCast,map_ratCast]
  rw [coeff_smul,Algebra.smul_def,hr,LaurentSeries.algebraMap_apply,
    HahnSeries.C_apply,HahnSeries.coeff_single_mul,sub_zero,h n i]
  simp only [Pi.smul_apply,coeff_smul,smul_eq_mul,Rat.cast_mul]
  split <;> simp

theorem Expansion.move (h : Expansion p f) :
    Expansion (z • p) (SeedJetEvaluation.move f) := by
  have hz : algebraMap QK L z = HahnSeries.single 1 1 := by
    change baseMap z = _
    rw [← RatFunc.algebraMap_X,baseMap_polynomial,Polynomial.map_X,Polynomial.coe_X]
    exact PowerSeries.coe_X
  intro n i
  rw [coeff_smul,Algebra.smul_def,hz,HahnSeries.coeff_single_mul,one_mul,h (n-1) i]
  change _ = if n < 0 then 0 else
    ((SeedFactorialContinuation.shift 1 f n.toNat).coeff i : ℂ)
  rw [SeedFactorialContinuation.shift]
  by_cases hn : n < 0
  · rw [if_pos hn,if_pos (by omega : n-1 < 0)]
  by_cases h0 : n = 0
  · subst n; norm_num
  rw [if_neg hn,if_neg (by omega : ¬n-1 < 0),if_pos (by omega : 1 ≤ n.toNat),
    show (n-1).toNat = n.toNat-1 by omega]

theorem Expansion.polynomial (h : Expansion p f) (a : ℚ[X]) :
    Expansion (incQ a • p) (act a f) := by
  induction a using Polynomial.induction_on with
  | C a =>
    rw [RatFunc.algebraMap_C, show RatFunc.C a = (a : QK) from (by simp), act_C]
    exact h.rat a
  | add a b ha hb =>
    rw [map_add,add_smul,map_add,LinearMap.add_apply]
    exact ha.add hb
  | monomial n a ih =>
    rw [pow_succ',← mul_assoc, mul_comm (C a) X,mul_assoc,map_mul,RatFunc.algebraMap_X,
      mul_smul,map_mul act,Module.End.mul_apply,act_X]
    exact ih.move

theorem Expansion.shifted (h : Expansion p f) (a : ℚ) :
    Expansion (shift D a p) (delta f - a • f) := by
  have hid : LogSolution D (LinearMap.id : L[X] →ₗ[QK] L[X]) := fun _ => rfl
  intro n i
  have he := hid.coeff_shift p a n i
  simp only [LinearMap.id_apply,h n i,h n (i+1)] at he
  rw [he]
  by_cases hn : n < 0
  · simp [hn]
  have hn' : (n : ℂ) = (n.toNat : ℂ) := by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ n)).symm
  change _ = if n < 0 then 0 else (((eulerAction X f - a • f) n.toNat).coeff i : ℂ)
  simp only [if_neg hn,hn',Pi.sub_apply,Pi.smul_apply,eulerAction,X_comp,action_add,
    action_X,action_C,coeff_sub,coeff_add,coeff_smul,coeff_derivative,smul_eq_mul,
    Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_one]
  ring

private theorem z_deriv_pow (k : ℕ) : z * (z^k)′ = (k:QK)*z^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Derivation.leibniz,show Differential.deriv z = 1 from rationalParameter_X,
      smul_eq_mul,smul_eq_mul,Nat.cast_succ]
    linear_combination z * ih

private theorem euler_step (f : LogSeries ℚ) (k : ℕ) :
    eulerAction (descPochhammer ℚ (k+1)) f =
      delta (eulerAction (descPochhammer ℚ k) f) - (k:ℚ) • eulerAction (descPochhammer ℚ k) f := by
  funext n
  change _ = (eulerAction X (eulerAction (descPochhammer ℚ k) f) -
    (k:ℚ) • eulerAction (descPochhammer ℚ k) f) n
  rw [descPochhammer_succ_right,mul_comm,← map_natCast (C : ℚ →+* ℚ[X])]
  have hsub (a b c : ℚ[X]) : action (a-b) c = action a c - action b c := by
    simp only [action,map_sub,LinearMap.sub_apply]
  simp only [eulerAction,mul_comp,sub_comp,X_comp,C_comp,action_mul,
    Pi.sub_apply,Pi.smul_apply,hsub,action_C]

/-- Falling factorials in θ correspond to ordinary derivatives with
their poles removed by the same power of the parameter. -/
theorem Expansion.falling (h : Expansion p f) (k : ℕ) :
    Expansion (z^k • (polynomialConnection.deriv^[k]) p) (eulerAction (descPochhammer ℚ k) f) := by
  induction k with
  | zero =>
    have he : eulerAction (1 : ℚ[X]) f = f := by funext n; simp [eulerAction,action]
    simpa only [pow_zero,one_smul,Function.iterate_zero_apply,descPochhammer_zero,he] using h
  | succ k ih =>
    have he (u : L[X]) : shift D (k:ℚ) (z^k • u) = z^(k+1) • polynomialConnection.deriv u := by
      rw [shift,polynomialConnection.leibniz,smul_add,smul_smul,smul_smul,smul_smul,
        Rat.cast_natCast,z_deriv_pow,pow_succ']
      abel
    rw [Function.iterate_succ_apply',euler_step,← he]
    exact ih.shifted (k:ℚ)

end
end BinomialPowerSums.GeometricObstruction
