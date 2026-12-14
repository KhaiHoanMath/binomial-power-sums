import BinomialPowerSums.FormalMatrixFundamental
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The lower ordinary and alternating Euler systems

The blocks have dimensions three, two, and four. They retain the
inhomogeneous constants for the ordinary cubic and quartic companions.
The combined residue at the origin is nilpotent of exponent at most
three, while all three blocks are ordinary at `z = 1/32`.
-/

namespace BinomialPowerSums.LowerEulerSystems

open scoped Matrix PowerSeries
noncomputable section

abbrev Index := Fin 3 ⊕ (Fin 2 ⊕ Fin 4)

section Ring
variable {R : Type*} [CommRing R]

def ordinaryDen (z : R) : R := (1+z)*(1-8*z)
def signedDen (z : R) : R := 1-27*z
def quarticDen (z : R) : R := 1-12*z-64*z^2

/-- Coordinates are `(y, θy, c)` with constant inhomogeneous coordinate `c`. -/
def ordinaryBlock (z di : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0,1,0;
    (z*(2+8*z))*di,(7*z+16*z^2)*di,(12*z)*di;
    0,0,0]

/-- Coordinates are `(y, θy)` for the normalized alternating cubic. -/
def signedBlock (z ei : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0,1;(6*z)*ei,(27*z)*ei]

/-- Coordinates are `(y, θy, θ²y, c)` for the two ordinary quartic rows. -/
def quarticBlock (z pi : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0,1,0,0;
    0,0,1,0;
    (2*z+60*z^2)*pi,(10*z+188*z^2)*pi,(18*z+192*z^2)*pi,(20*z)*pi;
    0,0,0,0]

/-- A block-diagonal form which is natural under every ring homomorphism. -/
def rawMatrix (z di ei pi : R) : Matrix Index Index R :=
  Matrix.fromBlocks (ordinaryBlock z di) 0 0
    (Matrix.fromBlocks (signedBlock z ei) 0 0 (quarticBlock z pi))

theorem ordinaryBlock_map {S : Type*} [CommRing S] (f : R →+* S) (z di : R) :
    (ordinaryBlock z di).map f = ordinaryBlock (f z) (f di) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ordinaryBlock,map_ofNat]

theorem signedBlock_map {S : Type*} [CommRing S] (f : R →+* S) (z ei : R) :
    (signedBlock z ei).map f = signedBlock (f z) (f ei) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signedBlock,map_ofNat]

theorem quarticBlock_map {S : Type*} [CommRing S] (f : R →+* S) (z pi : R) :
    (quarticBlock z pi).map f = quarticBlock (f z) (f pi) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quarticBlock,map_ofNat]

theorem rawMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (z di ei pi : R) :
    (rawMatrix z di ei pi).map f = rawMatrix (f z) (f di) (f ei) (f pi) := by
  simp only [rawMatrix,Matrix.fromBlocks_map,ordinaryBlock_map,signedBlock_map,
    quarticBlock_map,Matrix.map_zero,map_zero]

theorem rawMatrix_zero (di ei pi : R) : rawMatrix 0 di ei pi = rawMatrix 0 0 0 0 := by
  simp [rawMatrix,ordinaryBlock,signedBlock,quarticBlock]

theorem residue_cube : (rawMatrix (0 : R) 0 0 0)^3 = 0 := by
  have ho : (ordinaryBlock (0 : R) 0)^3 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ordinaryBlock,pow_succ,Matrix.mul_apply,Fin.sum_univ_succ]
  have hs : (signedBlock (0 : R) 0)^3 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [signedBlock,pow_succ,Matrix.mul_apply,Fin.sum_univ_succ]
  have hq : (quarticBlock (0 : R) 0)^3 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [quarticBlock,pow_succ,Matrix.mul_apply,Fin.sum_univ_succ]
  simp only [rawMatrix,Matrix.fromBlocks_diagonal_pow,ho,hs,hq,Matrix.fromBlocks_zero]

end Ring

section Series

variable {K : Type*} [Field K] [CharZero K]

def rationalMatrix : Matrix Index Index (RatFunc K) :=
  rawMatrix RatFunc.X (ordinaryDen RatFunc.X)⁻¹ (signedDen RatFunc.X)⁻¹
    (quarticDen RatFunc.X)⁻¹

def originMatrix : Matrix Index Index K⟦X⟧ :=
  rawMatrix PowerSeries.X (ordinaryDen PowerSeries.X)⁻¹ (signedDen PowerSeries.X)⁻¹
    (quarticDen PowerSeries.X)⁻¹

omit [CharZero K] in
theorem origin_constant : (originMatrix (K := K)).map PowerSeries.constantCoeff =
    rawMatrix 0 0 0 0 := by
  rw [originMatrix,rawMatrix_map,PowerSeries.constantCoeff_X]
  exact rawMatrix_zero _ _ _

omit [CharZero K] in
theorem origin_residue_cube : ((originMatrix (K := K)).map PowerSeries.constantCoeff)^3 = 0 := by
  rw [origin_constant]
  exact residue_cube

omit [CharZero K] in
theorem origin_constant_nilpotent :
    IsNilpotent ((originMatrix (K := K)).map PowerSeries.constantCoeff) :=
  ⟨3,origin_residue_cube⟩

/-- A formal coordinate centered at the fifth-power conifold. -/
def conifoldParameter : K⟦X⟧ := (PowerSeries.X+1)*PowerSeries.C (1/32)

omit [CharZero K] in
theorem conifoldParameter_constant : PowerSeries.constantCoeff (conifoldParameter (K := K)) =
    1/32 := by simp [conifoldParameter]

theorem conifold_ordinaryDen_constant :
    PowerSeries.constantCoeff (ordinaryDen (conifoldParameter (K := K))) = 99/128 := by
  norm_num [ordinaryDen,conifoldParameter,map_ofNat]

theorem conifold_signedDen_constant :
    PowerSeries.constantCoeff (signedDen (conifoldParameter (K := K))) = 5/32 := by
  norm_num [signedDen,conifoldParameter,map_ofNat]

theorem conifold_quarticDen_constant :
    PowerSeries.constantCoeff (quarticDen (conifoldParameter (K := K))) = 9/16 := by
  norm_num [quarticDen,conifoldParameter,map_ofNat]

/-- The ordinary differential coefficient matrix with respect to `x=32z-1`. -/
def conifoldMatrix : Matrix Index Index K⟦X⟧ :=
  (PowerSeries.X+1 : K⟦X⟧)⁻¹ • rawMatrix conifoldParameter (ordinaryDen conifoldParameter)⁻¹
    (signedDen conifoldParameter)⁻¹ (quarticDen conifoldParameter)⁻¹

/-- An actual normalized fundamental system for all lower blocks at `z=1/32`. -/
def conifoldFundamental : (Matrix Index Index K⟦X⟧)ˣ :=
  NilpotentResidueGauge.ordinaryFundamental conifoldMatrix

theorem conifoldFundamental_constant :
    (conifoldFundamental (K := K) : Matrix Index Index K⟦X⟧).map PowerSeries.constantCoeff = 1 :=
  NilpotentResidueGauge.ordinaryFundamental_constant conifoldMatrix

theorem conifoldFundamental_derivative :
    (fun i j => PowerSeries.derivative K
      ((conifoldFundamental (K := K) : Matrix Index Index K⟦X⟧) i j)) =
      conifoldMatrix*(conifoldFundamental (K := K) : Matrix Index Index K⟦X⟧) :=
  NilpotentResidueGauge.ordinaryFundamental_derivative conifoldMatrix

end Series
end
end BinomialPowerSums.LowerEulerSystems
