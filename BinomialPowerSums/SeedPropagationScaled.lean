import BinomialPowerSums.CompanionBlocksEuler
import BinomialPowerSums.MinimalDerivativeBasis

/-!
# Polynomial Euler representatives of arbitrary elements of a cyclic module

Every vector in the Laurent derivative span can be scaled by a nonzero
rational function to an Euler transform of the original Taylor sequence.
We keep the *value* of the operator throughout, so this applies equally
well to rows which do not annihilate the seed.
-/

namespace BinomialPowerSums.SeedPropagation

open DifferentialBound DifferentialEquation SeedEulerTransfer HarmonicPeriods Polynomial Finset
open scoped LaurentSeries RatFunc HahnSeries PowerSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "F" => RatFunc ℚ
local notation "L" => LaurentSeries ℚ

/-- Finite Euler rows without a prescribed bound on the shift. -/
def combine (u : ℕ → ℚ) : (ℕ →₀ ℚ[X]) →+ Series where
  toFun P := PowerSeries.mk fun n => ∑ i ∈ range (n+1), (P i).eval (n : ℚ) * u (n-i)
  map_zero' := by ext n; simp
  map_add' P Q := by ext n; simp [add_mul, sum_add_distrib]

theorem combine_output (u : ℕ → ℚ) (P : ℕ →₀ ℚ[X]) :
    ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]), combine u P = PowerSeries.mk (outputs Q u) := by
  let d := P.support.sup id
  refine ⟨d, fun i => P i.val, ?_⟩
  ext n
  let h := fun j => if j ≤ n then (P j).eval (n : ℚ) * u (n-j) else 0
  simp only [combine, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk, outputs]
  calc
    _ = ∑ j ∈ range (n+1), h j := by
      refine sum_congr rfl fun j hj => ?_
      exact (if_pos (mem_range_succ_iff.mp hj)).symm
    _ = ∑ j ∈ range (d+1), h j := by
      by_cases hn : n ≤ d
      · exact sum_subset (range_mono (by omega)) fun j _ hj =>
          if_neg (by simp at hj; omega)
      · symm
        apply sum_subset (range_mono (by omega))
        intro j _ hj
        have hp : P j = 0 := by
          apply Finsupp.notMem_support_iff.mp
          intro hc
          have hd : j ≤ d := Finset.le_sup (f := id) hc
          exact hj (mem_range_succ_iff.mpr hd)
        simp [h, hp]
    _ = _ := (Fin.sum_univ_eq_sum_range h _).symm

theorem combine_term (u : ℕ → ℚ) (m k : ℕ) (hk : k ≤ m) (p : ℚ[X]) :
    ∃ P, combine u P =
      PowerSeries.X^m * ((p : Series) * ((PowerSeries.derivative ℚ)^[k]) (PowerSeries.mk u)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P+Q, by rw [map_add, hP, hQ, Polynomial.coe_add, add_mul, mul_add]⟩
  | monomial l a =>
    let i := m-k+l
    let q := C a * (descPochhammer ℚ k).comp (X-C (i:ℚ))
    refine ⟨Finsupp.single i q, ?_⟩
    have hm (g : Series) : PowerSeries.X^m * (((monomial l a : ℚ[X]) : Series) * g) =
        PowerSeries.C a * (PowerSeries.X^(m+l) * g) := by
      rw [← C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
        Polynomial.coe_X, pow_add]
      ring
    ext n
    rw [hm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp only [combine, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk]
    by_cases hi : i ≤ n
    · rw [sum_eq_single_of_mem i (mem_range_succ_iff.mpr hi)]
      · simp only [Finsupp.single_eq_same, q, eval_mul, eval_C, eval_comp,
          eval_sub, eval_X, ← Nat.cast_sub hi, descPochhammer_eval_eq_descFactorial]
        by_cases hn : m+l ≤ n
        · rw [if_pos hn, PowerSeries.coeff_iterate_derivative, PowerSeries.coeff_mk,
            show n-i = (n-(m+l))+k by dsimp [i]; omega, Nat.add_descFactorial_eq_ascFactorial]
          ring
        · rw [if_neg hn, Nat.descFactorial_eq_zero_iff_lt.mpr (by dsimp [i]; omega)]
          simp
      · intro j _ hj
        simp [Finsupp.single_eq_of_ne hj]
    · rw [if_neg (by dsimp [i] at hi; omega), mul_zero]
      refine sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := by have := mem_range.mp hj; omega
      simp [Finsupp.single_eq_of_ne hji]

theorem scaled_value (u : ℕ → ℚ) {m : ℕ} (R : Fin (m+1) → F) :
    ∃ c : F, c ≠ 0 ∧ ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]),
      (HahnSeries.ofPowerSeries ℤ ℚ) (PowerSeries.mk (outputs Q u)) =
        c • ∑ i, R i • laurentJet (PowerSeries.mk u) i.val := by
  obtain ⟨D,P,hD,hP,_⟩ := exists_polynomial_operator R
  choose T hT using fun i : Fin (m+1) => combine_term u m i.val (by omega) (P i)
  obtain ⟨d,Q,hQ⟩ := combine_output u (∑ i, T i)
  let φ := algebraMap ℚ[X] F
  let ψ := algebraMap F L
  refine ⟨φ (X^m * D), (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) hD), d, Q, ?_⟩
  have hp (p : ℚ[X]) : HahnSeries.ofPowerSeries ℤ ℚ (p : Series) = ψ (φ p) :=
    RatFunc.coe_coe p
  rw [← hQ, map_sum, map_sum]
  have hs (z : F) (v : L) : z • v = ψ z * v := Algebra.smul_def z v
  simp only [hs, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hT, ← Polynomial.coe_X, ← Polynomial.coe_pow, map_mul, map_mul, hp, hp]
  simp only [φ, ψ, hP, map_mul, mul_assoc]
  rfl

/-- The scaling does not require the vector to be a Taylor series before
the polynomial denominators and the derivative poles are removed. -/
theorem scaled_vector {m : ℕ} {u : ℕ → ℚ}
    (hm : IsLeast {k | HasRationalOrderAtMost k (PowerSeries.mk u)} m)
    (x : (formalJetMap (PowerSeries.mk u)).range) :
    ∃ c : F, c ≠ 0 ∧ ∃ (d : ℕ) (Q : Fin (d+1) → ℚ[X]),
      (HahnSeries.ofPowerSeries ℤ ℚ) (PowerSeries.mk (outputs Q u)) = c • x.val := by
  have hx := (span_jets_eq_range_of_least hm).ge x.prop
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
  let R : Fin (m+1) → F := Fin.snoc (α := fun _ => F) a 0
  have he : ∑ i, R i • laurentJet (PowerSeries.mk u) i.val = x.val := by
    rw [Fin.sum_univ_castSucc]
    have hz (v : L) : (0 : F) • v = 0 := by
      rw [Algebra.smul_def, map_zero, zero_mul]
    simpa only [R, Fin.snoc_castSucc, Fin.snoc_last, hz, add_zero, Fin.val_castSucc] using ha
  simpa only [he] using scaled_value u R

end
end BinomialPowerSums.SeedPropagation
