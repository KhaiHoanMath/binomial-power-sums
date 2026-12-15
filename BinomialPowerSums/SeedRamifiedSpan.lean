import BinomialPowerSums.SeedRamifiedRows

/-! # The rows span the full scalar dual

The truncated exponential is triangular with identity constant term.
Descending induction recovers every Laurent row from the solution rows.
A left inverse over the Laurent field then recovers every coordinate of
the rational module.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.RowSpan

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

open Rows
variable [Algebra QK E] [Differential E] (h : IsCover he oneC)
  (F : Frame he n d V) {N : Matrix (Fin d) (Fin d) ℂ}

private theorem row_mem (T : Submodule E (V →ₗ[QK] E)) (hn : N^b = 0)
    (hs : ∀ i k, solution h F N b i k ∈ T) (i : Fin d) (k : ℕ) :
    row h F N i k ∈ T := by
  suffices ∀ l k, b ≤ k+l → row h F N i k ∈ T from this b k (by omega)
  intro l
  induction l with
  | zero =>
    intro k hk
    have hz : row h F N i k = 0 := by
      apply LinearMap.ext
      intro v
      change coefficient (chain F N k v i) = 0
      rw [chain_tail hn (by omega : b ≤ k),Pi.zero_apply,map_zero]
    rw [hz]
    exact T.zero_mem
  | succ l ih =>
    intro k hk
    by_cases hb : b = 0
    · exact ih k (by omega)
    have hx := hs i k
    have h0 : 0 ∈ Finset.range b := Finset.mem_range.mpr (by omega)
    rw [solution_eq_sum,← Finset.add_sum_erase _ _ h0,pow_zero,Nat.factorial_zero,
      Nat.cast_one,div_one,one_smul,Nat.add_zero] at hx
    refine (T.add_mem_iff_left ?_).mp hx
    refine T.sum_mem fun j hj => T.smul_mem _ (ih _ ?_)
    have := (Finset.mem_erase.mp hj).1
    omega

private theorem coord_mem (T : Submodule E (V →ₗ[QK] E))
    (hr : ∀ i, row h F N i 0 ∈ T) (j : Fin n) :
    (Algebra.linearMap QK E).comp (F.basis.coord j) ∈ T := by
  have heq : (Algebra.linearMap QK E).comp (F.basis.coord j) =
      ∑ i, coefficient (F.inverse j i) • row h F N i 0 := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply,Module.Basis.coord_apply,Algebra.linearMap_apply,h.scalar,
      eval_coeff,RatFunc.algebraMap_C,← congrFun (F.coord_recover v) j,
      Matrix.mulVec_apply,dotProduct,map_sum,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,LinearMap.smul_apply,smul_eq_mul]
    change coefficient (F.inverse j i) * coefficient (F.coord v i) =
      coefficient (F.inverse j i) * coefficient (chain F N 0 v i)
    rw [chain_zero]
  rw [heq]
  exact T.sum_mem fun i _ => T.smul_mem _ (hr i)

theorem span (T : Submodule E (V →ₗ[QK] E)) (hn : N^b = 0)
    (hs : ∀ i k, solution h F N b i k ∈ T) (g : V →ₗ[QK] E) : g ∈ T := by
  have heq : g = ∑ j, g (F.basis j) • (Algebra.linearMap QK E).comp (F.basis.coord j) := by
    apply LinearMap.ext
    intro v
    conv_lhs => rw [← F.basis.sum_repr v,map_sum]
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.map_smul,Algebra.smul_def,mul_comm]
    rfl
  rw [heq]
  exact T.sum_mem fun j _ => T.smul_mem _
    (coord_mem h F T (fun i => row_mem h F T hn hs i 0) j)

end
end BinomialPowerSums.GeometricObstruction.Ramified.RowSpan
