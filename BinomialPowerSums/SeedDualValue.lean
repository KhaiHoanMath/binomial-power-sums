import BinomialPowerSums.SeedDualRegular
import BinomialPowerSums.SeedDualSpecialize
import BinomialPowerSums.SeedOrder

/-! # The moment identities after a change of coefficients -/

namespace BinomialPowerSums.SeedDual

open TensorChains Module Finset PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries HahnSeries RatFunc Differential
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

attribute [local instance] constantsTower
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {r : ℕ} {F : Type} [Field F] [Algebra K F]
local notation "t" => (emb PowerSeries.X)

def coord (i j : Fin r) : Dual ℂ (Space ℂ r) where
  toFun v := v i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def value (φ : L →ₗ[K] F) : (ℕ → Space ℂ r) →+ Space F r where
  toFun U i j := φ (pairing U (coord i j))
  map_zero' := by
    ext i j
    change φ (emb (seriesOf 0 (coord i j))) = 0
    rw [show seriesOf 0 (coord i j) = 0 by ext; simp [seriesOf],map_zero,map_zero]
  map_add' U V := by
    ext i j
    change φ (emb (seriesOf (U+V) (coord i j))) =
      φ (emb (seriesOf U (coord i j))) + φ (emb (seriesOf V (coord i j)))
    rw [← map_add, ← map_add]
    congr 2

theorem value_apply (φ : L →ₗ[K] F) (U : ℕ → Space ℂ r) (i j : Fin r) :
    value φ U i j = φ (emb (PowerSeries.mk fun n => U n i j)) := rfl

theorem value_lower (φ : L →ₗ[K] F) (U : ℕ → Space ℂ r) :
    value φ (fun n => lower ℂ r (U n)) = lower F r (value φ U) := by
  ext i j
  rw [value_apply,lower_apply]
  simp only [lower_apply,value_apply]
  split_ifs
  · rw [← map_add,← map_add]; congr 2
  · simp
  · simp
  · rw [show PowerSeries.mk (fun _ => (0:ℂ)+0) = 0 by ext; simp]
    simp

theorem value_pow (φ : L →ₗ[K] F) (U : ℕ → Space ℂ r) (k : ℕ) :
    value φ (fun n => (lower ℂ r ^ k) (U n)) = (lower F r ^ k) (value φ U) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ',End.mul_apply,value_lower,ih]

theorem value_correction (φ : L →ₗ[K] F) (D : ℕ → ℕ → Space ℂ r) (k : ℕ) :
    value φ (fun n => correction (fun i => D i n) k) =
      correction (fun i => value φ (D i)) k := by
  induction k with
  | zero =>
    simp only [correction,range_zero,sum_empty]
    exact map_zero _
  | succ k ih =>
    simp only [correction_step]
    change value φ (D k + fun n => lower ℂ r (correction (fun i => D i n) k)) = _
    rw [map_add,value_lower,ih]

theorem value_wrap [NeZero r] (φ : L →ₗ[K] F) (U : ℕ → Space ℂ r) (a : ℂ) :
    value φ (fun n => wrap a r (U n)) =
      wrap (algebraMap K F (algebraMap ℂ K a)) r (value φ U) := by
  have hm (g : ℕ → ℂ) : φ (emb (PowerSeries.mk fun n => a * g n)) =
      algebraMap K F (algebraMap ℂ K a) * φ (emb (PowerSeries.mk g)) := by
    rw [← Algebra.smul_def,← map_smul,← smulK,← HahnSeries.C_mul_eq_smul,
      ← LaurentSeries.algebraMap_apply,← emb_C,← map_mul]
    congr 2
    ext
    simp
  ext i j
  simp only [wrap,LinearMap.coe_mk,AddHom.coe_mk,value_apply]
  split_ifs
  · rw [← hm,← map_add,← map_add]; congr 2
  · simp
  · simp only [zero_add,hm]
  · rw [show PowerSeries.mk (fun _ => (0:ℂ)+0) = 0 by ext; simp]
    simp

def weight (U : ℕ → V) (n : ℕ) := (n : ℂ) • U n

theorem pairing_weight (U : ℕ → V) (f : Dual ℂ V) :
    pairing (weight U) f = eulerD (pairing U f) := by
  change emb (seriesOf (weight U) f) = t * laurentD (emb (seriesOf U f))
  rw [deriv_emb,← map_mul]
  congr 1
  ext n
  cases n with
  | zero => simp [seriesOf,weight,PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    simp [seriesOf,weight,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,mul_comm]

def shift (U : ℕ → V) : ℕ → V
  | 0 => 0
  | n+1 => U n

theorem pairing_shift (U : ℕ → V) (f : Dual ℂ V) :
    pairing (shift U) f = t * pairing U f := by
  change emb (seriesOf (shift U) f) = t * emb (seriesOf U f)
  rw [← map_mul]
  congr 1
  ext n
  cases n with
  | zero => simp [seriesOf,shift,PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n => simp [seriesOf,shift,PowerSeries.coeff_succ_X_mul]

theorem value_shift (φ : L →ₗ[K] F) (U : ℕ → Space ℂ r) :
    value φ (shift U) = (algebraMap K F RatFunc.X) • value φ U := by
  ext i j
  change φ (pairing (shift U) (coord i j)) =
    algebraMap K F RatFunc.X * φ (pairing U (coord i j))
  rw [pairing_shift,t_smul,map_smul,Algebra.smul_def]

end
end BinomialPowerSums.SeedDual
