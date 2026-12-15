import BinomialPowerSums.SeedRamifiedField

/-! # Truncated exponential rows for logarithmic frames

A finite chain of Laurent coefficients with Euler defect the next
coefficient gives a horizontal logarithmic polynomial by exponential
summation. We record its translation bound in the formal field.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Exponential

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

/-- Exponential sum truncated at order `b`. -/
def series (b : ℕ) (u : ℕ → L) : L[X] :=
  ∑ i ∈ Finset.range b, C (u i / i.factorial) * X^i

theorem coeff (u : ℕ → L) (b k : ℕ) :
    (series b u).coeff k = if k < b then u k / k.factorial else 0 := by
  simp [series,finsetSum_coeff]

theorem coeff_of_bound {u : ℕ → L} (hz : ∀ i, b ≤ i → u i = 0) (k : ℕ) :
    (series b u).coeff k = u k / k.factorial := by
  rw [coeff]
  split
  · rfl
  · rw [hz k (by omega),zero_div]

theorem add (b : ℕ) (u v : ℕ → L) :
    series b (fun k => u k + v k) = series b u + series b v := by
  apply Polynomial.ext
  intro k
  rw [coeff,coeff_add,coeff,coeff]
  split <;> simp [add_div]

theorem smul (b : ℕ) (a : L) (u : ℕ → L) :
    series b (fun k => a * u k) = C a * series b u := by
  apply Polynomial.ext
  intro k
  rw [coeff,coeff_C_mul,coeff]
  split <;> simp [mul_div_assoc]

theorem total_series (u v : ℕ → L)
    (hu : ∀ i, b ≤ i → u i = 0) (hv : ∀ i, b ≤ i → v i = 0)
    (h : ∀ i, (e : L) * v i = x * (u i)′ + u (i+1)) :
    total (series b u) = C (e : L) * series b v := by
  apply Polynomial.ext
  intro k
  rw [total_coeff,coeff_of_bound hu,coeff_of_bound hu,coeff_C_mul,coeff_of_bound hv,
    ← mul_div_assoc (e : L),h]
  have hk : (k.factorial : L) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hs : (k : L) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [div_eq_mul_inv (u k), Derivation.leibniz,Derivation.leibniz_inv,
    Derivation.map_natCast, Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem eval_coeff (p : L[X]) :
    evaluate (one_ne_zero : (1 : ℂ) ≠ 0) p = inc p := by
  change inc (p.map _) = _
  congr 1
  apply Polynomial.ext
  intro n
  rw [coeff_map]
  apply (rotate (one_ne_zero : (1 : ℂ) ≠ 0)).injective
  change rotate _ ((rotate _).symm (p.coeff n)) = _
  rw [RingEquiv.apply_symm_apply]
  ext m
  rw [rotate_coeff,one_zpow,one_mul]

theorem variation_bound [Algebra QK E] (σ : E ≃ₐ[QK] E)
    (hfix : ∀ a : L, σ (coefficient a) = coefficient a)
    (ht : σ logarithm = logarithm + 1) (u : ℕ → L) (b : ℕ) :
    (variation σ)^[b] (inc (series b u)) = 0 := by
  let a : ℕ → E := fun k => if k < b then coefficient (u k / k.factorial) else 0
  have h : inc (series b u) = ∑ k ∈ Finset.range (b+1), a k * logarithm^k := by
    rw [Finset.sum_range_succ,show a b = 0 by simp [a],zero_mul,add_zero,series,map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [show a k = coefficient (u k / k.factorial) from if_pos (Finset.mem_range.mp hk),
      map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
    rfl
  have ha (k : ℕ) (_ : k ≤ b) : σ (a k) = a k := by
    unfold a
    split
    · exact hfix _
    · exact map_zero σ
  rw [h,variation_log_series ht a b ha,show a b = 0 by simp [a],zero_mul]

end
end BinomialPowerSums.GeometricObstruction.Ramified.Exponential
