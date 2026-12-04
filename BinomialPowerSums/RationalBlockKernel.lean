import BinomialPowerSums.DeformedPeriods
import BinomialPowerSums.DividedGeometric

/-! # Rational integrand on the product of the actual harmonic cubes -/

namespace BinomialPowerSums.HarmonicPeriods

open Finset Set

noncomputable section

/-- The block parameters in the multiplicative divided differences are
products of the coordinates of the corresponding unit cubes. -/
def blockSteps (e : (Bool × ℕ) →₀ ℕ) (v : (i : Block e) → Fin (i.1.val.2+1) → ℝ) :
    List (Bool × ℝ) :=
  (univ : Finset (Block e)).toList.map fun i ↦ (i.1.val.1, ∏ k, v i k)

/-- A rational function in the two torus-scaled variables and every cube
coordinate, given by finitely many multiplicative divided differences. -/
def rationalBlockKernel (e : (Bool × ℕ) →₀ ℕ) (A B : ℂ)
    (v : (i : Block e) → Fin (i.1.val.2+1) → ℝ) : ℂ :=
  dividedGeometric (blockSteps e v) A B

private theorem shell_eq_divided (e : (Bool × ℕ) →₀ ℕ) (n : ℕ) (A B : ℂ)
    (v : (i : Block e) → Fin (i.1.val.2+1) → ℝ) :
    shell e n A B v = dividedShell (blockSteps e v) n A B := by
  simp only [shell, dividedShell, blockSteps, List.map_map, Finset.prod_map_toList,
    Function.comp_apply, blockKernel, kernel, Complex.ofReal_prod, Complex.ofReal_sum, Complex.ofReal_pow]

/-- Absolute convergence inside the polydisc and pointwise equality with
the rational function throughout the interior of the product of cubes. -/
theorem shell_hasSum_rational (e : (Bool × ℕ) →₀ ℕ) (A B : ℂ)
    (v : (i : Block e) → Fin (i.1.val.2+1) → ℝ) (h : ‖A‖+‖B‖ < 1)
    (hv : ∀ i k, v i k ∈ Set.Ioo 0 1) :
    HasSum (fun n ↦ shell e n A B v) (rationalBlockKernel e A B v) := by
  simp only [shell_eq_divided,rationalBlockKernel]
  apply hasSum_dividedShell _ _ _ h
  intro s hs
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
  change 0 ≤ ∏ k, v i k ∧ (∏ k, v i k) < 1
  refine ⟨prod_nonneg (fun k _ ↦ (hv i k).1.le),?_⟩
  have hp := Finset.prod_lt_prod_of_nonempty (s := (univ : Finset (Fin (i.1.val.2+1))))
    (g := fun _ ↦ (1:ℝ)) (fun k _ ↦ (hv i k).1) (fun k _ ↦ (hv i k).2) univ_nonempty
  simpa using hp

theorem shell_tsum_eq_rational (e : (Bool × ℕ) →₀ ℕ) (A B : ℂ)
    (v : (i : Block e) → Fin (i.1.val.2+1) → ℝ) (h : ‖A‖+‖B‖<1)
    (hv : ∀ i k, v i k ∈ Set.Ioo 0 1) :
    (∑' n, shell e n A B v) = rationalBlockKernel e A B v :=
  (shell_hasSum_rational e A B v h hv).tsum_eq

end
end BinomialPowerSums.HarmonicPeriods
