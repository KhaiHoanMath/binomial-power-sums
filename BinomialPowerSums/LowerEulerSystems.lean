import BinomialPowerSums.LowerEulerEquations
import BinomialPowerSums.DifferentialFundamentalMatrix

/-!
# The lower systems in their local coefficient fields

Power-series inverses are transported only for denominators with nonzero
constant coefficient. The conifold comparison retains the factor `32`
in the original parameter derivative.
-/

namespace BinomialPowerSums.LowerEulerSystems

open scoped Matrix PowerSeries Differential
noncomputable section
set_option backward.isDefEq.respectTransparency false

section Maps

variable {K F : Type*} [Field K] [Field F]

/-- A unit power series has the same inverse in every target field. -/
theorem map_series_inverse (φ : K⟦X⟧ →+* F) (s : K⟦X⟧)
    (hs : PowerSeries.constantCoeff s ≠ 0) : φ s⁻¹ = (φ s)⁻¹ := by
  have h : φ s * φ s⁻¹ = 1 := by
    rw [← map_mul,PowerSeries.mul_inv_cancel s hs,map_one]
  have hn : φ s ≠ 0 := by intro hz; simp [hz] at h
  calc
    φ s⁻¹ = (φ s)⁻¹*(φ s*φ s⁻¹) := by rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]
    _ = (φ s)⁻¹ := by rw [h,mul_one]

theorem originMatrix_map (φ : K⟦X⟧ →+* F) (ψ : RatFunc K →+* F)
    (hx : φ PowerSeries.X = ψ RatFunc.X) :
    (originMatrix (K := K)).map φ = (rationalMatrix (K := K)).map ψ := by
  simp only [originMatrix,rationalMatrix,rawMatrix_map]
  rw [map_series_inverse φ _ (by simp [ordinaryDen]),
    map_series_inverse φ _ (by simp [signedDen]),
    map_series_inverse φ _ (by simp [quarticDen])]
  simp only [ordinaryDen,signedDen,quarticDen,map_mul,map_add,map_sub,map_one,
    map_pow,map_ofNat,map_inv₀,hx]

/-- The same system expressed for the ordinary parameter derivative. -/
def ordinaryRationalMatrix : Matrix Index Index (RatFunc K) :=
  (RatFunc.X : RatFunc K)⁻¹ • rationalMatrix

variable [CharZero K] [CharZero F]

private theorem conifoldParameter_scaled :
    (32 : K⟦X⟧)*conifoldParameter = PowerSeries.X+1 := by
  have hc : (32 : K⟦X⟧)*PowerSeries.C (1/32) = 1 := by
    rw [← map_ofNat (PowerSeries.C : K →+* K⟦X⟧) 32,← map_mul]
    norm_num
  rw [conifoldParameter]
  calc
    (32 : K⟦X⟧)*((PowerSeries.X+1)*PowerSeries.C (1/32)) =
        (PowerSeries.X+1)*(32*PowerSeries.C (1/32)) := by ring
    _ = _ := by rw [hc,mul_one]

theorem conifoldEuler_map (φ : K⟦X⟧ →+* F) (ψ : RatFunc K →+* F)
    (hx : φ conifoldParameter = ψ RatFunc.X) :
    (rawMatrix (conifoldParameter (K := K)) (ordinaryDen conifoldParameter)⁻¹
      (signedDen conifoldParameter)⁻¹ (quarticDen conifoldParameter)⁻¹).map φ =
        (rationalMatrix (K := K)).map ψ := by
  simp only [rationalMatrix,rawMatrix_map]
  rw [map_series_inverse φ _ (by rw [conifold_ordinaryDen_constant]; norm_num),
    map_series_inverse φ _ (by rw [conifold_signedDen_constant]; norm_num),
    map_series_inverse φ _ (by rw [conifold_quarticDen_constant]; norm_num)]
  simp only [ordinaryDen,signedDen,quarticDen,map_mul,map_add,map_sub,map_one,
    map_pow,map_ofNat,map_inv₀,hx]

/-- Compatibility with the original parameter derivative `32 d/dx`. -/
theorem conifoldMatrix_map_scaled (φ : K⟦X⟧ →+* F) (ψ : RatFunc K →+* F)
    (hx : φ conifoldParameter = ψ RatFunc.X) :
    (32 : F) • (conifoldMatrix (K := K)).map φ = (ordinaryRationalMatrix (K := K)).map ψ := by
  have hx' : φ (PowerSeries.X+1) = (32 : F)*ψ RatFunc.X := by
    have h := congrArg φ (conifoldParameter_scaled (K := K))
    simpa only [map_mul,map_ofNat,hx] using h.symm
  have hr := conifoldEuler_map φ ψ hx
  have hz : ψ RatFunc.X ≠ 0 := (map_ne_zero_iff _ ψ.injective).mpr RatFunc.X_ne_zero
  ext i j
  change (32 : F)*φ ((PowerSeries.X+1)⁻¹ *
    rawMatrix (conifoldParameter (K := K)) (ordinaryDen conifoldParameter)⁻¹
      (signedDen conifoldParameter)⁻¹ (quarticDen conifoldParameter)⁻¹ i j) =
    ψ (RatFunc.X⁻¹ * rationalMatrix i j)
  rw [map_mul,map_mul,map_inv₀,map_series_inverse φ _ (by simp),hx']
  rw [show φ (rawMatrix (conifoldParameter (K := K)) (ordinaryDen conifoldParameter)⁻¹
      (signedDen conifoldParameter)⁻¹ (quarticDen conifoldParameter)⁻¹ i j) =
      ψ (rationalMatrix i j) from congrFun (congrFun hr i) j]
  field_simp [hz]

end Maps

section Fundamental

variable {K F : Type*} [Field K] [CharZero K] [Field F] [CharZero F] [Differential F]

/-- The local fundamental matrix transported to a differential field. -/
def mappedConifoldFundamental (φ : K⟦X⟧ →+* F) : (Matrix Index Index F)ˣ :=
  DifferentialMatrix.mapUnit φ (conifoldFundamental (K := K))

theorem mappedConifoldFundamental_equation (φ : K⟦X⟧ →+* F) (ψ : RatFunc K →+* F)
    (hx : φ conifoldParameter = ψ RatFunc.X)
    (hd : ∀ s : K⟦X⟧, (φ s)′ = 32*φ (PowerSeries.derivative K s)) :
    DifferentialMatrix.derivative (mappedConifoldFundamental φ : Matrix Index Index F) =
      (ordinaryRationalMatrix (K := K)).map ψ *
        (mappedConifoldFundamental φ : Matrix Index Index F) := by
  rw [← conifoldMatrix_map_scaled φ ψ hx]
  ext i j
  change (φ ((conifoldFundamental (K := K) : Matrix Index Index K⟦X⟧) i j))′ = _
  rw [hd]
  have h := congrFun (congrFun (conifoldFundamental_derivative (K := K)) i) j
  rw [h,RingHom.map_matrix_mul]
  simp only [mappedConifoldFundamental,DifferentialMatrix.mapUnit_val,Matrix.smul_mul,
    Matrix.smul_apply,smul_eq_mul]

end Fundamental
end
end BinomialPowerSums.LowerEulerSystems
