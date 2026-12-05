import BinomialPowerSums.TorusResidue
import BinomialPowerSums.TorusMoments
import BinomialPowerSums.FixedFiberHaar

/-! # Haar evaluation and the algebraic residue on the split torus

The normalized logarithmic period takes the constant Laurent coefficient.
After this identification the connection differentiates that coefficient.
-/

namespace BinomialPowerSums.TorusResidue

open TorusSymbol AddCircle MeasureTheory
open scoped BigOperators Differential

noncomputable section

variable {K : Type*} [Field K] [Algebra K ℂ] {d : ℕ}

private theorem coord_natPow (k : ℕ) (x : UnitAddCircle) :
    circleCoord x ^ k = fourier (k:ℤ) x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, Nat.cast_succ, fourier_add]; rfl

private theorem coord_zpow (k : ℤ) (x : UnitAddCircle) :
    circleCoord x ^ k = fourier k x := by
  cases k with
  | ofNat k =>
    change circleCoord x ^ (k : ℤ) = fourier (k : ℤ) x
    rw [zpow_natCast, coord_natPow]
  | negSucc k =>
    rw [zpow_negSucc]
    apply inv_eq_of_mul_eq_one_right
    rw [coord_natPow, ← fourier_add, show ((k+1 : ℕ) : ℤ) + Int.negSucc k = 0 by omega, fourier_zero]

private theorem integral_one_character (k : ℤ) :
    (∫ x : UnitAddCircle, circleCoord x ^ k ∂haarAddCircle) = if k = 0 then 1 else 0 := by
  simp only [coord_zpow]
  have h := congrFun (fourierCoeff_fourier (T := 1) k) 0
  rw [fourierCoeff] at h
  by_cases hk : k = 0
  · subst k; simp
  · simpa [Pi.single_eq_of_ne (Ne.symm hk), hk] using h

/-- Normalized Haar integration kills every nontrivial Laurent monomial. -/
theorem integral_character (m : Fin d → ℤ) :
    (∫ x : Fin d → UnitAddCircle, ∏ i, circleCoord (x i) ^ (m i) ∂torusHaar (Fin d)) =
      if m = 0 then 1 else 0 := by
  classical
  rw [torusHaar, integral_fintype_prod_eq_prod (fun i x ↦ circleCoord x ^ m i)]
  simp only [integral_one_character]
  by_cases hm : m = 0
  · simp [hm]
  · rw [if_neg hm]
    obtain ⟨i,hi⟩ : ∃ i, m i ≠ 0 := by contrapose! hm; exact funext hm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The value of a Laurent polynomial on the real unit torus. -/
def laurentValue (f : Laurent K d) (x : Fin d → UnitAddCircle) : ℂ :=
  ∑ m ∈ f.coeff.support, algebraMap K ℂ (f.coeff m) * ∏ i, circleCoord (x i) ^ (m i)

/-- The normalized logarithmic period agrees with the algebraic residue in all dimensions. -/
theorem integral_laurentValue (f : Laurent K d) :
    (∫ x, laurentValue f x ∂torusHaar (Fin d)) = algebraMap K ℂ (residue f) := by
  classical
  unfold laurentValue
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_character]
    change _ = algebraMap K ℂ (f.coeff 0)
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm
      simp [hm]
    · intro h
      simp [Finsupp.notMem_support_iff.mp h]
  · intro m _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    apply continuous_const.mul
    apply continuous_finsetProd
    intro i _
    simp only [coord_zpow]
    exact (fourier (m i)).continuous.comp (continuous_apply i)

/-- The actual Haar period realizes the rank-one residue isomorphism. -/
theorem integral_eq_topResidueEquiv [CharZero K] (f : Laurent K d) :
    (∫ x, laurentValue f x ∂torusHaar (Fin d)) =
      algebraMap K ℂ (topResidueEquiv ((exactForms K d).mkQ f)) := by
  rw [integral_laurentValue, topResidueEquiv_mk]
  rfl

/-- The period of the parameter derivative is the derivative of the residue,
specialized through the chosen embedding of the coefficient field. -/
theorem integral_coefficient_derivative [Differential K] (f : Laurent K d) :
    (∫ x, laurentValue (coefficientConnection.deriv f) x ∂torusHaar (Fin d)) =
      algebraMap K ℂ (Differential.deriv (residue f)) := by
  rw [integral_laurentValue]
  rfl

section PrincipalOpen

open RelativeTopDeRham RelativeTopDeRham.FixedFiber HarmonicPeriods MvPolynomial

abbrev TorusPolynomial (K : Type*) [Field K] (d : ℕ) := MvPolynomial (Index d 0) K

private def coordinateUnit (K : Type*) [Field K] {d : ℕ} (i : Fin d) :
    (OpenRing (1 : TorusPolynomial K d))ˣ := (torus_coordinate_isUnit (1 : TorusPolynomial K d) i).unit

/-- The Laurent polynomial times the logarithmic volume form, expressed in
the ordinary coordinate volume basis on the torus itself. -/
def logarithmicDensity (f : Laurent K d) : OpenRing (1 : TorusPolynomial K d) :=
  ∑ m ∈ f.coeff.support, (algebraMap (TorusPolynomial K d) _ (C (f.coeff m))) *
    ∏ i : Fin d, (↑((coordinateUnit K i) ^ (m i - 1)) : OpenRing (1 : TorusPolynomial K d))

private theorem density_value (f : Laurent K d) (z : Chain d 0) :
    mixedAlgebraValue (1 : TorusPolynomial K d) (logarithmicDensity f) z * ∏ i, circleCoord (z.1 i) =
      laurentValue f z.1 := by
  let hX (i : Fin d) : circleCoord (z.1 i) ≠ 0 := Circle.coe_ne_zero _
  have hp : mixedValue (polarPolynomial (1 : TorusPolynomial K d)) z ≠ 0 := by
    simp only [mixedValue,polarPolynomial,one_mul,eval₂_prod,eval₂_X,
      mixedCoordinates,Sum.elim_inl]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hX i)
  let E : OpenRing (1 : TorusPolynomial K d) →+* ℂ := IsLocalization.Away.lift (polarPolynomial (1 : TorusPolynomial K d))
    (g := eval₂Hom (algebraMap K ℂ) (mixedCoordinates z)) (isUnit_iff_ne_zero.mpr hp)
  have hE (p : TorusPolynomial K d) : E (algebraMap _ _ p) = mixedValue p z := IsLocalization.Away.lift_eq _ _ _
  have hEcoord (i : Fin d) : E (↑(coordinateUnit K i)) = circleCoord (z.1 i) := by
    rw [coordinateUnit, IsUnit.unit_spec, coordinate, hE, mixedValue, eval₂_X]
    rfl
  have hpow (i : Fin d) (r : ℤ) :
      E (↑((coordinateUnit K i)^r)) = circleCoord (z.1 i)^r := by
    calc
      _ = (↑(((Units.map E.toMonoidHom) (coordinateUnit K i))^r) : ℂ) := by
        rw [← map_zpow]
        rfl
      _ = _ := by rw [Units.val_zpow_eq_zpow_val]; exact congrArg (· ^ r) (hEcoord i)
  rw [mixedAlgebraValue_eq_lift _ _ _ hp]
  change E (logarithmicDensity f) * _ = _
  rw [logarithmicDensity, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [map_mul, hE, map_prod, mixedValue, eval₂_C, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [hpow, ← zpow_add_one₀ (hX i), sub_add_cancel]

/-- The entire split torus has no poles on its real integration chain. -/
theorem regular_one : Regular (1 : TorusPolynomial K d) := by
  apply regular_of_denominator
  intro x _
  rw [map_one]
  exact one_ne_zero

/-- On the same principal-open period pairing used for the general relative
forms, the class of a Laurent density has period equal to its constant term. -/
theorem normalizedPeriod_logarithmicDensity (f : Laurent K d) :
    normalizedPeriod (1 : TorusPolynomial K d) regular_one
      (topClass (coordinate (1 : TorusPolynomial K d))
        (RelativePeriodAlgebra.fiberDerivative (polarPolynomial (1 : TorusPolynomial K d))) (logarithmicDensity f)) =
      algebraMap K ℂ (residue f) := by
  rw [normalizedPeriod_topClass_haar]
  simp_rw [density_value]
  rw [integral_fun_fst, integral_laurentValue]
  have hmass : (volume.restrict (cube 0) : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
    rw [Measure.real, Measure.restrict_apply_univ, cube, volume_pi, Measure.pi_pi]
    simp
  rw [hmass, one_smul]

end PrincipalOpen

end
end BinomialPowerSums.TorusResidue
