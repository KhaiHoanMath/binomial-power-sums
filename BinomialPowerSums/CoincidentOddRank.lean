import BinomialPowerSums.CoincidentOddAffine
import BinomialPowerSums.ExponentialLinearIndependence
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # An infinite independent selection of actual odd harmonic corrections

Distinct coefficient indices have distinct exponential growth in the
exponent.  The coefficient functionals on the span of the normalized odd
corrections are consequently independent, forcing that span to be
infinite dimensional.  A basis selected from the generating family
then yields infinitely many distinct exponents.
-/
namespace BinomialPowerSums.Coincident.OddHarmonicRank
open Finset Filter PowerSeries Submodule HarmonicRank SignedHarmonicDigits
open scoped Topology PowerSeries
noncomputable section

def rationalRows (n r : ℕ) : ℚ := coeff (n+1) (halfAffine (r+4))
def realRows (n r : ℕ) : ℝ := (rationalRows n r : ℝ)

theorem realRows_independent : LinearIndependent ℝ realRows := by
  apply linearIndependent_of_exponential_limits realRows
    (fun n => (peak (2*(n+1)+1):ℝ))
    (fun n => leading (n+1)*(peak (2*(n+1)+1):ℝ)^5)
  · intro a b hab
    change (peak (2*(a+1)+1):ℝ) < (peak (2*(b+1)+1):ℝ)
    exact_mod_cast peak_strictMonoOn (by change 1 ≤ 2*(a+1)+1; omega)
      (by change 1 ≤ 2*(b+1)+1; omega) (by omega : 2*(a+1)+1 < 2*(b+1)+1)
  · intro n
    exact_mod_cast peak_pos (2*(n+1)+1)
  · exact shifted_leading_ne_zero
  · exact shifted_affine_limit

theorem rationalRows_independent : LinearIndependent ℚ rationalRows := by
  classical
  rw [linearIndependent_iff']
  intro s a ha i hi
  have he : ∑ j ∈ s, (a j : ℝ) • realRows j = 0 := by
    funext r
    have h := congrFun ha r
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h ⊢
    simp only [realRows]
    exact_mod_cast h
  have h := (linearIndependent_iff'.mp realRows_independent) s
    (fun j ↦ (a j : ℝ)) he i hi
  exact_mod_cast h

def affineSpan : Submodule ℚ ℚ⟦X⟧ :=
  span ℚ (Set.range fun r : ℕ ↦ halfAffine (r+4))

def coefficientOnSpan (n : ℕ) : affineSpan →ₗ[ℚ] ℚ :=
  (coeff (n+1)).comp affineSpan.subtype

theorem coefficientOnSpan_independent : LinearIndependent ℚ coefficientOnSpan := by
  classical
  rw [linearIndependent_iff']
  intro s a ha i hi
  apply (linearIndependent_iff'.mp rationalRows_independent) s a ?_ i hi
  funext r
  let x : affineSpan := ⟨halfAffine (r+4),subset_span (Set.mem_range_self r)⟩
  have h := LinearMap.congr_fun ha x
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply,coefficientOnSpan,
    LinearMap.comp_apply,Submodule.subtype_apply,LinearMap.zero_apply,
    Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,rationalRows,x] using h

theorem affineSpan_not_finite : ¬ Module.Finite ℚ affineSpan := by
  intro h
  let : Module.Finite ℚ affineSpan := h
  have hfin : Finite ℕ := coefficientOnSpan_independent.finite
  exact not_finite ℕ

/-- Infinitely many actual exponents can be selected with independent
affine harmonic corrections.  No rank or independence hypothesis is
left on the binomial family. -/
theorem exists_independent_affine :
    ∃ e : ℕ → ℕ, Function.Injective e ∧
      (∀ i, 4 ≤ e i) ∧ LinearIndependent ℚ (fun i ↦ halfAffine (e i)) := by
  obtain ⟨κ,a,ha,hspan,hli⟩ := exists_linearIndependent' ℚ (fun r : ℕ ↦ halfAffine (r+4))
  have hnot : ¬ Finite κ := by
    intro hfin
    let : Finite κ := hfin
    have hfinite := Module.Finite.span_of_finite ℚ (Set.finite_range
      ((fun r : ℕ ↦ halfAffine (r+4)) ∘ a))
    rw [hspan] at hfinite
    exact affineSpan_not_finite hfinite
  let : Infinite κ := not_finite_iff_infinite.mp hnot
  let e := Infinite.natEmbedding κ
  refine ⟨fun i ↦ a (e i)+4,?_,fun _ ↦ by dsimp; omega,?_⟩
  · intro i j he
    exact e.injective (ha (Nat.add_right_cancel he))
  · exact hli.comp e e.injective

end
end BinomialPowerSums.Coincident.OddHarmonicRank
