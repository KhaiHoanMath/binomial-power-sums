import BinomialPowerSums.SeedRamifiedGauge
import BinomialPowerSums.SeedRamifiedExponential

/-! # Explicit solution rows after reduction to the residue

Apply successive powers of the constant residue matrix to the frame.
The Euler defect of each Laurent row is the next row. Summing along
such a chain with the logarithmic exponential produces a horizontal
functional. The residue index bounds every chain length.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Rows

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
local instance : Differential L := ⟨laurentD⟩
local instance : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

open Polynomial
local notation "E" => QuarticJet.Frobenius.LogField
local notation "inc" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

variable {e b n : ℕ} {he : 0 < e} {c : ℂ} {hc : c ≠ 0}

open Gauge Exponential
variable {d : ℕ} {V : Type} [AddCommGroup V] [Module QK V]
  {D : Connection QK V}
local notation "Mat" => (Matrix (Fin d) (Fin d) ℂ)
local notation "oneC" => (one_ne_zero : (1 : ℂ) ≠ 0)

variable (F : Frame he n d V) (N : Matrix (Fin d) (Fin d) ℂ)

def chain (F : Frame he n d V) (N : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) (v : V) : Fin d → L :=
  (intoLaurent (PowerSeries.C (N^k))).mulVec (F.coord v)

theorem chain_zero (v : V) : chain F N 0 v = F.coord v := by
  rw [chain,pow_zero,map_one,map_one,Matrix.one_mulVec]

theorem chain_add (k : ℕ) (v w : V) : chain F N k (v+w) = chain F N k v + chain F N k w := by
  rw [chain,map_add,Matrix.mulVec_add]; rfl

theorem chain_smul (k : ℕ) (a : QK) (v : V) :
    chain F N k (a • v) = pull he (baseMap a) • chain F N k v := by
  rw [chain,F.coord_smul,Matrix.mulVec_smul]; rfl

variable {F N}

theorem chain_tail (hn : N^b = 0) {k : ℕ} (hk : b ≤ k) (v : V) :
    chain F N k v = 0 := by
  rw [chain,pow_eq_zero_of_le hk hn,map_zero,map_zero,Matrix.zero_mulVec]

theorem chain_equation (h : F.IsLogarithmic D (PowerSeries.C N)) (k : ℕ) (v : V)
    (i : Fin d) :
    (e : L) * chain F N k (z • D.deriv v) i =
      x * (chain F N k v i)′ + chain F N (k+1) v i := by
  have heq : (e : L) • F.coord (z • D.deriv v) =
      (fun j => x * (F.coord v j)′) + (intoLaurent (PowerSeries.C N)).mulVec (F.coord v) :=
    funext (h v)
  change ((e : L) • (intoLaurent (PowerSeries.C (N^k))).mulVec (F.coord (z • D.deriv v))) i = _
  rw [← Matrix.mulVec_smul,heq,Matrix.mulVec_add,Pi.add_apply,Matrix.mulVec_mulVec,
    chain,chain,pow_succ,map_mul,map_mul,euler_product,FormalNilpotentGauge.euler_C,
    map_zero,Matrix.zero_mulVec,Pi.zero_apply,zero_add]

variable [Algebra QK E] [Differential E] (h : IsCover he oneC)

def row (h : IsCover he oneC) (F : Frame he n d V) (N : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) (k : ℕ) :
    V →ₗ[QK] E where
  toFun v := coefficient (chain F N k v i)
  map_add' v w := by rw [chain_add,Pi.add_apply,map_add]
  map_smul' a v := by
    rw [chain_smul,Pi.smul_apply,smul_eq_mul,map_mul,Algebra.smul_def,RingHom.id_apply,
      h.scalar,eval_coeff,RatFunc.algebraMap_C]
    rfl

def solution (h : IsCover he oneC) (F : Frame he n d V) (N : Matrix (Fin d) (Fin d) ℂ) (b : ℕ) (i : Fin d) (k : ℕ) :
    V →ₗ[QK] E where
  toFun v := inc (Exponential.series b (fun l => chain F N (k+l) v i))
  map_add' v w := by
    simp only [chain_add,Pi.add_apply]
    rw [Exponential.add,map_add]
  map_smul' a v := by
    simp only [chain_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [Exponential.smul,map_mul,Algebra.smul_def,h.scalar,eval_coeff]

theorem horizontal (hs : F.IsLogarithmic D (PowerSeries.C N)) (hn : N^b = 0)
    (i : Fin d) (k : ℕ) : D.IsSolution (solution h F N b i k) := by
  intro v
  let p (w : V) := Exponential.series b (fun l => chain F N (k+l) w i)
  have hp : total (p v) = C (e : L) * p (z • D.deriv v) := by
    refine total_series _ _ (fun l hl => congrFun (chain_tail (F := F) hn
      (show b ≤ k+l by omega) v) i) (fun l hl => congrFun (chain_tail (F := F) hn
      (show b ≤ k+l by omega) _) i) ?_
    intro l
    rw [← Nat.add_assoc k l 1]
    exact chain_equation hs (k+l) v i
  have heq := congrArg (evaluate oneC) hp
  rw [evaluate_total,map_mul,evaluate_C,map_natCast,map_natCast,eval_coeff,eval_coeff] at heq
  have hscale : (e : E) * algebraMap QK E z ≠ 0 :=
    mul_ne_zero (by exact_mod_cast he.ne') ((map_ne_zero_iff _ (algebraMap QK E).injective).mpr
      (RatFunc.X_ne_zero : z ≠ 0))
  apply mul_left_cancel₀ hscale
  rw [mul_assoc,h.chain,mul_assoc,← Algebra.smul_def z,← LinearMap.map_smul]
  exact heq

theorem solution_eq_sum (F : Frame he n d V) (N : Matrix (Fin d) (Fin d) ℂ) (b : ℕ) (i : Fin d) (k : ℕ) :
    solution h F N b i k =
      ∑ l ∈ Finset.range b, (logarithm^l / (l.factorial : E)) • row h F N i (k+l) := by
  apply LinearMap.ext
  intro v
  change inc (Exponential.series b _) = _
  rw [Exponential.series,map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,LinearMap.smul_apply,
    smul_eq_mul,map_div₀,map_natCast]
  change coefficient (chain F N (k+l) v i) / (l.factorial : E) * logarithm^l =
      logarithm^l / (l.factorial : E) * coefficient (chain F N (k+l) v i)
  ring

end
end BinomialPowerSums.GeometricObstruction.Ramified.Rows
