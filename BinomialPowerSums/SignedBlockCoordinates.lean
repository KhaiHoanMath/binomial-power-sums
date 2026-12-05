import BinomialPowerSums.RelativeTopDeRham
import BinomialPowerSums.PeriodDifferentiation

/-! # The signed period polynomials on the algebraic torus and cube

Each block variable is the product of its interval coordinates. The two
angular variables are the products of `1+uᵢ` and `1+uᵢ⁻¹`, respectively.
The second product is the first divided by the product of all the `uᵢ`.
-/

namespace BinomialPowerSums.HarmonicPeriods.SignedBlockCoordinates

open MvPolynomial Finset RelativePeriodAlgebra
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

/-- The separate interval coordinates, with one coordinate for each entry of a block. -/
abbrev CubeIndex (e : (Bool × ℕ) →₀ ℕ) := (i : Block e) × Fin (i.1.val.2+1)

abbrev SpatialIndex (s : ℕ) (e : (Bool × ℕ) →₀ ℕ) :=
  RelativeTopDeRham.Index s (Fintype.card (CubeIndex e))

variable (s : ℕ) (e : (Bool × ℕ) →₀ ℕ)

/-- The common angular monomial. Inverting it inverts every torus coordinate. -/
def torusMonomial (K : Type*) [Field K] : MvPolynomial (SpatialIndex s e) K :=
  ∏ i : Fin s, X (.inl i)

abbrev TorusRing (K : Type*) [Field K] := CoordinateRing (torusMonomial s e K)

section Substitution
variable {K : Type*} [Field K] (c : ℚ →+* K)

/-- The two angular products and the block products as Laurent polynomials. -/
def spatialVariable : Block e ⊕ Bool → TorusRing s e K :=
  Sum.elim (fun i => ∏ k : Fin (i.1.val.2+1),
    coordinate (torusMonomial s e K) (.inr ((Fintype.equivFin _) (⟨i,k⟩ : CubeIndex e))))
    (fun b =>
      let u : TorusRing s e K := ∏ i : Fin s, (1 + coordinate (torusMonomial s e K) (.inl i))
      if b then u * IsLocalization.Away.invSelf (torusMonomial s e K) else u)

/-- Substitution of the actual geometric coordinates into the signed coefficients. -/
def spatialCoefficient : SignedCoefficients (Block e) →+* TorusRing s e K :=
  MvPolynomial.eval₂Hom ((algebraMap K _).comp c) (spatialVariable s e)

/-- Evaluate the signed parameter at `z` in the torus coordinate ring. -/
def spatialPolynomial (z : K) : Polynomial (SignedCoefficients (Block e)) →+* TorusRing s e K :=
  Polynomial.eval₂RingHom (spatialCoefficient s e c) (algebraMap K _ z)

end Substitution

local instance : Differential (RatFunc ℚ) := rationalParameter

private theorem deriv_prod_zero {R : Type*} [CommRing R] (d : Derivation ℤ R R)
    {ι : Type*} (f : ι → R) (h : ∀ i, d (f i) = 0) (I : Finset ι) : d (∏ i ∈ I, f i) = 0 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih => simp [hi, h, ih]

/-- The angular Jacobian does not depend on the external parameter. -/
theorem torusMonomial_fixed :
    coefficientDerivative (torusMonomial s e (RatFunc ℚ)) = 0 :=
  deriv_prod_zero coefficientDerivative _ (fun _ => coefficientDerivative_X _) _

private theorem spatialVariable_fixed (a : Block e ⊕ Bool) :
    parameterDerivative (torusMonomial s e (RatFunc ℚ)) (spatialVariable s e a) = 0 := by
  let T := torusMonomial s e (RatFunc ℚ)
  let d := parameterDerivative T
  have hu : d (∏ i : Fin s, (1 + coordinate T (.inl i))) = 0 :=
    deriv_prod_zero d _ (fun i => by simp [d]) _
  have hinv : d (IsLocalization.Away.invSelf T) = 0 := by
    rw [d.leibniz_of_mul_eq_one (b := algebraMap _ _ T) (by rw [mul_comm, IsLocalization.Away.mul_invSelf])]
    simp [d, T, torusMonomial_fixed]
  cases a with
  | inl i =>
    let f := fun k : Fin (i.1.val.2+1) =>
      coordinate T (.inr ((Fintype.equivFin _) (⟨i,k⟩ : CubeIndex e)))
    change d (∏ k, f k) = 0
    exact deriv_prod_zero d f (fun _ => parameter_coordinate T _) univ
  | inr b =>
    cases b
    · exact hu
    · change d ((∏ i : Fin s, (1 + coordinate T (.inl i))) * _) = 0
      rw [d.leibniz, hu, hinv, smul_zero, smul_zero, zero_add]

private theorem spatialCoefficient_fixed (a : SignedCoefficients (Block e)) :
    parameterDerivative (torusMonomial s e (RatFunc ℚ)) (spatialCoefficient s e RatFunc.C a) = 0 := by
  induction a using MvPolynomial.induction_on with
  | C q =>
    simp only [spatialCoefficient, eval₂Hom_C, RingHom.comp_apply, parameter_algebraMap]
    change algebraMap _ _ (rationalParameter.deriv (algebraMap _ _ (Polynomial.C q))) = 0
    rw [rationalParameter_algebraMap, Polynomial.derivative_C, map_zero, map_zero]
  | add _ _ hp hq => simp [hp,hq]
  | mul_X a i ih =>
    rw [map_mul, Derivation.leibniz, ih, smul_zero, add_zero]
    simp [spatialCoefficient, spatialVariable_fixed]

/-- Algebraic differentiation in `ℚ(z)` of a signed block polynomial is
ordinary polynomial differentiation in its outer variable. -/
theorem spatialPolynomial_derivative (p : Polynomial (SignedCoefficients (Block e))) :
    parameterDerivative (torusMonomial s e (RatFunc ℚ))
      (spatialPolynomial s e RatFunc.C RatFunc.X p) =
      spatialPolynomial s e RatFunc.C RatFunc.X p.derivative := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [ha,hb]
  | monomial n a =>
    simp only [spatialPolynomial, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, spatialCoefficient_fixed, smul_zero,
      add_zero, parameter_algebraMap, Polynomial.derivative_monomial, map_mul, map_natCast]
    change _ • (_ • _ • algebraMap _ _ (rationalParameter.deriv RatFunc.X)) = _
    rw [rationalParameter_X, map_one]
    have normalize {R : Type} [CommRing R] (a z : R) (n : ℕ) :
        a • (n • z • (1:R)) = a * n * z := by simp [nsmul_eq_mul, mul_assoc]
    exact normalize (R := TorusRing s e (RatFunc ℚ)) (spatialCoefficient s e RatFunc.C a)
      ((algebraMap _ _ (RatFunc.X : RatFunc ℚ))^(n-1)) n

/-- The second localization removes the poles of the supplied block denominator. -/
abbrev PolarRing (B : Polynomial (SignedCoefficients (Block e))) :=
  Localization.Away (spatialPolynomial s e RatFunc.C RatFunc.X B)

/-- A signed block polynomial in the ring where the polar denominator is invertible. -/
def onOpen (B : Polynomial (SignedCoefficients (Block e))) :
    Polynomial (SignedCoefficients (Block e)) →+* PolarRing s e B :=
  (algebraMap _ _).comp (spatialPolynomial s e RatFunc.C RatFunc.X)

/-- The signed block integrand, before multiplication by the logarithmic volume form. -/
def signedQuotient (A B : Polynomial (SignedCoefficients (Block e))) : PolarRing s e B :=
  onOpen s e B A * IsLocalization.Away.invSelf (spatialPolynomial s e RatFunc.C RatFunc.X B)

theorem signedQuotient_mul (A B : Polynomial (SignedCoefficients (Block e))) :
    signedQuotient s e A B * onOpen s e B B = onOpen s e B A := by
  unfold signedQuotient
  rw [mul_assoc, mul_comm _ (onOpen s e B B)]
  have h := IsLocalization.Away.mul_invSelf (S := PolarRing s e B) (spatialPolynomial s e RatFunc.C RatFunc.X B)
  exact (congrArg (fun z => onOpen s e B A*z) h).trans (mul_one _)

/-- The parameter derivative on the actual open for the given signed denominator. -/
def polarDerivative (B : Polynomial (SignedCoefficients (Block e))) :
    Derivation ℤ (PolarRing s e B) (PolarRing s e B) :=
  liftEtale (PolarRing s e B) (parameterDerivative (torusMonomial s e (RatFunc ℚ)))

theorem polarDerivative_onOpen (B p : Polynomial (SignedCoefficients (Block e))) :
    polarDerivative s e B (onOpen s e B p) = onOpen s e B p.derivative := by
  unfold polarDerivative onOpen
  simp only [RingHom.comp_apply, liftEtale_algebraMap, spatialPolynomial_derivative]

/-- On the complement of the signed denominator, `(A/B)′B²=A′B−AB′` holds in the
coordinate algebra itself. The numerator is the same polynomial used to differentiate
under the compact-chain integral. -/
theorem signedQuotient_derivative (A B : Polynomial (SignedCoefficients (Block e))) :
    (onOpen s e B B)^2 * polarDerivative s e B (signedQuotient s e A B) =
      onOpen s e B (A.derivative*B-A*B.derivative) := by
  rw [quotient_rule (polarDerivative s e B) (signedQuotient_mul s e A B),
    polarDerivative_onOpen, polarDerivative_onOpen, map_sub, map_mul, map_mul, mul_comm (onOpen s e B B)]

section Chain
open TorusSymbol
open scoped ComplexConjugate

/-- Specialize the spatial coordinates at a point of the real torus times the cube. -/
def chainCoordinates (θ : Fin s → UnitAddCircle) (v : (i : Block e) → Fin (i.1.val.2+1) → ℝ) :
    SpatialIndex s e → ℂ := Sum.elim (fun i => circleCoord (θ i)) (fun j =>
      let y := (Fintype.equivFin (CubeIndex e)).symm j
      (v y.1 y.2 : ℂ))

/-- At a torus point the angular monomial is a unit, so evaluation extends to all
Laurent polynomials in the angular variables. -/
def atChain (θ : Fin s → UnitAddCircle) (v : (i : Block e) → Fin (i.1.val.2+1) → ℝ) :
    TorusRing s e ℂ →+* ℂ :=
  IsLocalization.Away.lift (torusMonomial s e ℂ) (g := MvPolynomial.eval (chainCoordinates s e θ v)) (by
    apply isUnit_iff_ne_zero.mpr
    simp only [torusMonomial, map_prod, eval_X, chainCoordinates, Sum.elim_inl]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Circle.coe_ne_zero _))

variable (θ : Fin s → UnitAddCircle) (v : (i : Block e) → Fin (i.1.val.2+1) → ℝ)

private theorem atChain_polynomial (p : MvPolynomial (SpatialIndex s e) ℂ) :
    atChain s e θ v (algebraMap _ _ p) = MvPolynomial.eval (chainCoordinates s e θ v) p :=
  IsLocalization.Away.lift_eq _ _ _

private theorem atChain_coordinate (i : SpatialIndex s e) :
    atChain s e θ v (coordinate (torusMonomial s e ℂ) i) = chainCoordinates s e θ v i := by
  rw [coordinate, atChain_polynomial, eval_X]

private theorem atChain_constant (z : ℂ) : atChain s e θ v (algebraMap ℂ _ z) = z := by
  rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (SpatialIndex s e) ℂ) (TorusRing s e ℂ),
    atChain_polynomial, MvPolynomial.algebraMap_eq, eval_C]

private theorem atChain_spatialVariable (i : Block e ⊕ Bool) :
    atChain s e θ v (spatialVariable s e i) = Sum.elim (fun i : Block e => ((∏ k, v i k : ℝ) : ℂ))
      (fun b : Bool => if b then conj (torusProduct θ) else torusProduct θ) i := by
  cases i with
  | inl i =>
    simp only [spatialVariable, Sum.elim_inl, map_prod, atChain_coordinate, Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro k _
    exact congrArg (fun y : CubeIndex e => (v y.1 y.2 : ℂ))
      ((Fintype.equivFin (CubeIndex e)).symm_apply_apply ⟨i,k⟩)
  | inr b =>
    have hU : atChain s e θ v (∏ i : Fin s, (1+coordinate (torusMonomial s e ℂ) (.inl i))) = torusProduct θ := by
      simp [torusProduct, atChain_coordinate, chainCoordinates]
    cases b
    · exact hU
    · have hinv : atChain s e θ v (IsLocalization.Away.invSelf (torusMonomial s e ℂ)) = (∏ i, circleCoord (θ i))⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        have h := congrArg (atChain s e θ v) (IsLocalization.Away.mul_invSelf (S := TorusRing s e ℂ) (torusMonomial s e ℂ))
        rw [map_mul, atChain_polynomial, map_one] at h
        simpa only [torusMonomial, map_prod, eval_X, chainCoordinates, Sum.elim_inl] using h
      change atChain s e θ v (_ * _) = conj (torusProduct θ)
      rw [map_mul, hU, hinv]
      simp only [torusProduct, ← div_eq_mul_inv, ← Finset.prod_div_distrib, map_prod]
      apply Finset.prod_congr rfl
      intro i _
      have hn : circleCoord (θ i) ≠ 0 := Circle.coe_ne_zero _
      rw [map_add, map_one, add_div, div_self hn, one_div,
        Complex.inv_eq_conj (show ‖circleCoord (θ i)‖ = 1 from Circle.norm_coe _), add_comm]

/-- The algebraic substitution specializes to the same function used in the
compact-chain integral at every complex parameter, including zero. -/
theorem spatialPolynomial_atChain (p : Polynomial (SignedCoefficients (Block e))) (z : ℂ) :
    atChain s e θ v (spatialPolynomial s e (Rat.castHom ℂ) z p) = evaluateOnChain s e p z (θ,v) := by
  have coeff (a : SignedCoefficients (Block e)) :
      atChain s e θ v (spatialCoefficient s e (Rat.castHom ℂ) a) =
      signedEval (fun i => ∏ k, v i k) (torusProduct θ) (conj (torusProduct θ)) a := by
    induction a using MvPolynomial.induction_on with
    | C q => simp [spatialCoefficient, signedEval, atChain_constant]
    | add a b ha hb => simp [ha,hb]
    | mul_X a i h =>
      simp only [map_mul, h]
      congr 1
      simp only [spatialCoefficient, signedEval, eval₂Hom_X']
      exact atChain_spatialVariable s e θ v i
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [ha,hb,evaluateOnChain] at *
  | monomial n a =>
    simp [spatialPolynomial, Polynomial.coe_eval₂RingHom, evaluateOnChain,
      Polynomial.eval₂_monomial, coeff, atChain_constant]
end Chain

/-- The same numerator and denominator give the analytic integral and the algebraic
quotient rule on its open torus–cube. Both assertions refer to the original parameter. -/
theorem alternating_block_realization (e : (Bool × ℕ) →₀ ℕ) :
    ∃ A B : Polynomial (SignedCoefficients (Block e)),
      (∀ s, (onOpen s e B B)^2 * polarDerivative s e B (signedQuotient s e A B) =
        onOpen s e B (A.derivative*B-A*B.derivative)) ∧
      ∀ (s : ℕ) (w : ℂ), (2:ℝ)^(s+1)*‖w‖<1 →
        (∀ x : (Fin s → UnitAddCircle) × ((i : Block e) → Fin (i.1.val.2+1) → ℝ),
          (∀ i k, x.2 i k ∈ Set.Icc (0:ℝ) 1) →
            atChain s e x.1 x.2 (spatialPolynomial s e (Rat.castHom ℂ) (-(w^2)) B) ≠ 0) ∧
        (∫ x, atChain s e x.1 x.2 (spatialPolynomial s e (Rat.castHom ℂ) (-(w^2)) A) /
          atChain s e x.1 x.2 (spatialPolynomial s e (Rat.castHom ℂ) (-(w^2)) B)
          ∂(TorusSymbol.torusHaar (Fin s)).prod (blockMeasure e)) =
          (rationalBlockPeriod s e (-w) w + rationalBlockPeriod s e w (-w))/2 := by
  obtain ⟨A,B,h⟩ := alternating_regular_block e
  refine ⟨A,B,fun s => signedQuotient_derivative s e A B, ?_⟩
  intro s w hw
  simpa only [spatialPolynomial_atChain] using h s w hw


end
end BinomialPowerSums.HarmonicPeriods.SignedBlockCoordinates
