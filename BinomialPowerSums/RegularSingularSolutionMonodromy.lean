import BinomialPowerSums.RegularSingularMonodromy
import BinomialPowerSums.DifferentialVectorSolutions

/-!
# The residue bound for every formal logarithmic solution

Every solution of the Euler system has horizontal coordinates in the
constructed fundamental matrix. With no new constants those coordinates
are fixed by formal logarithm translation, so the residue nilpotence
bound applies to every solution vector, not merely the chosen basis.
-/

namespace BinomialPowerSums.DifferentialMatrix

open FormalMonodromy
open scoped Differential PowerSeries Matrix
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false

variable {K S n : Type*} [Field K] [CharZero K] [Field S] [CharZero S]
  [Differential S] [Fintype n] [DecidableEq n]

/-- Every horizontal vector of a regular-singular system satisfies the
same formal monodromy bound as its nilpotent residue. -/
theorem regularSingular_solution_variation_bound
    (f : K⟦X⟧ →+* S)
    (hf : ∀ a : K⟦X⟧, (f a)′ = f (PowerSeries.derivative K a))
    (hconstants : ∀ a : S, a′ = 0 → ∃ b : K, a = f (PowerSeries.C b))
    (A : Matrix n n K⟦X⟧) (hA : IsNilpotent (A.map PowerSeries.constantCoeff))
    (t : S) (ht : f PowerSeries.X*t′ = 1)
    (σ : S →+* S) (hσ : ∀ a : K⟦X⟧, σ (f a) = f a)
    (c : S) (htrans : σ t = t+c) (hc : σ c = c)
    (q : ℕ) (hq : (A.map PowerSeries.constantCoeff)^q = 0)
    (v : n → S) (hv : f PowerSeries.X • vectorDerivative v = A.map f *ᵥ v) :
    (vectorVariation σ)^[q] v = 0 := by
  let Y := logarithmicFundamental f A hA t
  let B : Matrix n n S := (f PowerSeries.X)⁻¹ • A.map f
  have hx : f PowerSeries.X ≠ 0 := by
    intro h
    rw [h,zero_mul] at ht
    exact zero_ne_one ht
  have hY : derivative (Y : Matrix n n S) = B * Y := by
    have h := logarithmicFundamental_euler f hf A hA t ht
    have hh := congrArg (fun M : Matrix n n S => (f PowerSeries.X)⁻¹ • M) h
    rw [smul_smul,inv_mul_cancel₀ hx,one_smul] at hh
    change derivative (Y : Matrix n n S) = ((f PowerSeries.X)⁻¹ • A.map f) * Y
    rw [Matrix.smul_mul]
    exact hh
  have hv' : vectorDerivative v = B *ᵥ v := by
    have h := congrArg (fun w : n → S => (f PowerSeries.X)⁻¹ • w) hv
    rw [smul_smul,inv_mul_cancel₀ hx,one_smul] at h
    change vectorDerivative v = ((f PowerSeries.X)⁻¹ • A.map f) *ᵥ v
    rw [Matrix.smul_mulVec]
    exact h
  let b : n → S := (↑Y⁻¹ : Matrix n n S) *ᵥ v
  have hb : ∀ i, σ (b i) = b i := by
    intro i
    have hd := congrFun (solution_coordinates_horizontal B Y hY v hv') i
    obtain ⟨a,ha⟩ := hconstants (b i) hd
    rw [ha]
    exact hσ (PowerSeries.C a)
  have he : (Y : Matrix n n S) *ᵥ b = v := by
    dsimp only [b]
    rw [Matrix.mulVec_mulVec,Units.mul_inv,Matrix.one_mulVec]
  have hYq : (variation σ.mapMatrix)^[q] (Y : Matrix n n S) = 0 :=
    logarithmicFundamental_variation_bound f A hA t σ hσ c htrans hc q hq
  rw [← he,vectorVariation_iterate_mulVec_fixed σ _ b hb q,hYq,Matrix.zero_mulVec]

end
end BinomialPowerSums.DifferentialMatrix
