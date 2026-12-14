import BinomialPowerSums.FormalMatrixFundamental
import BinomialPowerSums.NilpotentMatrixExponential

/-!
# Logarithmic fundamental matrices from nilpotent residues

A normalized formal gauge and a finite nilpotent exponential give an
invertible fundamental matrix in any differential field containing the
power series and a logarithm. Ordinary fundamental matrices map to that
field without adjoining a logarithm. All existence assertions here are
constructions from the coefficient recurrence.
-/

namespace BinomialPowerSums.DifferentialMatrix

open scoped Differential PowerSeries
open NilpotentResidueGauge
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

variable {K S n : Type*} [Field K] [CharZero K] [Field S] [CharZero S]
  [Differential S] [Fintype n] [DecidableEq n]

/-- The residue matrix after embedding the coefficient field. -/
def embeddedResidue (f : K⟦X⟧ →+* S) (A : Matrix n n K⟦X⟧) : Matrix n n S :=
  (A.map PowerSeries.constantCoeff).map (f.comp PowerSeries.C)

omit [CharZero K] [CharZero S] [Differential S] in
theorem embeddedResidue_nilpotent (f : K⟦X⟧ →+* S) (A : Matrix n n K⟦X⟧)
    (hA : IsNilpotent (A.map PowerSeries.constantCoeff)) :
    IsNilpotent (embeddedResidue f A) :=
  hA.map (f.comp PowerSeries.C).mapMatrix

omit [CharZero K] [CharZero S] [Fintype n] [DecidableEq n] in
theorem embeddedResidue_horizontal (f : K⟦X⟧ →+* S)
    (hf : ∀ a : K⟦X⟧, (f a)′ = f (PowerSeries.derivative K a))
    (A : Matrix n n K⟦X⟧) : derivative (embeddedResidue f A) = 0 := by
  ext i j
  change (f (PowerSeries.C (PowerSeries.constantCoeff (A i j))))′ = 0
  rw [hf,PowerSeries.derivative_C,map_zero]

/-- An actual invertible logarithmic fundamental matrix. -/
def logarithmicFundamental (f : K⟦X⟧ →+* S) (A : Matrix n n K⟦X⟧)
    (hA : IsNilpotent (A.map PowerSeries.constantCoeff)) (t : S) :
    (Matrix n n S)ˣ :=
  mapUnit f (gaugeUnit A hA) *
    nilpotentExpUnit (embeddedResidue f A) (embeddedResidue_nilpotent f A hA) t

omit [CharZero S] in
theorem mapped_gauge_equation (f : K⟦X⟧ →+* S)
    (hf : ∀ a : K⟦X⟧, (f a)′ = f (PowerSeries.derivative K a))
    (A : Matrix n n K⟦X⟧) (hA : IsNilpotent (A.map PowerSeries.constantCoeff)) :
    f PowerSeries.X • derivative (mapUnit f (gaugeUnit A hA) : Matrix n n S) =
      A.map f * (mapUnit f (gaugeUnit A hA) : Matrix n n S) -
        (mapUnit f (gaugeUnit A hA) : Matrix n n S) * embeddedResidue f A := by
  rw [mapUnit_val,gaugeUnit_val]
  ext i j
  have h := congrArg (fun M : Matrix n n K⟦X⟧ => f (M i j)) (gauge_equation A hA)
  simpa only [eulerMatrix,Matrix.mul_apply,Matrix.sub_apply,map_sub,map_sum,map_mul,
    embeddedResidue,Matrix.map_apply,RingHom.comp_apply,Matrix.smul_apply,
    smul_eq_mul,derivative_apply,hf] using h

/-- The Euler equation is satisfied by the constructed invertible matrix. -/
theorem logarithmicFundamental_euler (f : K⟦X⟧ →+* S)
    (hf : ∀ a : K⟦X⟧, (f a)′ = f (PowerSeries.derivative K a))
    (A : Matrix n n K⟦X⟧) (hA : IsNilpotent (A.map PowerSeries.constantCoeff))
    (t : S) (ht : f PowerSeries.X * t′ = 1) :
    f PowerSeries.X • derivative (logarithmicFundamental f A hA t : Matrix n n S) =
      A.map f * (logarithmicFundamental f A hA t : Matrix n n S) :=
  gauge_mul_nilpotent_exp (A.map f) (embeddedResidue f A)
    (embeddedResidue_horizontal f hf A) (embeddedResidue_nilpotent f A hA)
    (mapUnit f (gaugeUnit A hA)) (f PowerSeries.X) t ht
    (mapped_gauge_equation f hf A hA)

omit [CharZero S] in
/-- At an ordinary point the normalized formal solution matrix embeds
as a fundamental matrix without a logarithmic extension. -/
theorem ordinaryFundamental_map_equation (f : K⟦X⟧ →+* S)
    (hf : ∀ a : K⟦X⟧, (f a)′ = f (PowerSeries.derivative K a))
    (A : Matrix n n K⟦X⟧) :
    derivative (mapUnit f (ordinaryFundamental A) : Matrix n n S) =
      A.map f * (mapUnit f (ordinaryFundamental A) : Matrix n n S) := by
  rw [mapUnit_val]
  ext i j
  have h := congrArg (fun M : Matrix n n K⟦X⟧ => f (M i j))
    (ordinaryFundamental_derivative A)
  simpa only [Matrix.mul_apply,map_sum,map_mul,derivative_apply,Matrix.map_apply,hf] using h

end
end BinomialPowerSums.DifferentialMatrix
