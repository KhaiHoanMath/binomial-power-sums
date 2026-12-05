import BinomialPowerSums.SignedBlockCoordinates

/-! # Change of scalar field and derivatives of the actual block integrands

On the generic fiber these identities hold in the ring that inverts the torus
coordinates and the polar denominator. Changing scalar field preserves each
block polynomial and the quotient. Thus complex evaluation uses the same
polynomials as parameter differentiation in the algebraic model.
-/

namespace BinomialPowerSums.HarmonicPeriods.SignedBlockCoordinates
open MvPolynomial RelativePeriodAlgebra
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

variable (s : ℕ) (e : (Bool × ℕ) →₀ ℕ)
variable {K L : Type*} [Field K] [Field L] (φ : K →+* L)

private theorem map_torusMonomial : MvPolynomial.map φ (torusMonomial s e K) = torusMonomial s e L := by
  simp [torusMonomial]

/-- Extend a field embedding to the Laurent coordinates of the torus and cube. -/
def specializeTorus : TorusRing s e K →+* TorusRing s e L :=
  IsLocalization.Away.lift (torusMonomial s e K)
    (g := (algebraMap _ _).comp (MvPolynomial.map φ)) (by
      rw [RingHom.comp_apply, map_torusMonomial]
      exact IsLocalization.Away.algebraMap_isUnit _)

@[simp] theorem specializeTorus_polynomial (p : MvPolynomial (SpatialIndex s e) K) :
    specializeTorus s e φ (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.map φ p) :=
  IsLocalization.Away.lift_eq _ _ _

@[simp] theorem specializeTorus_constant (a : K) :
    specializeTorus s e φ (algebraMap K _ a) = algebraMap L _ (φ a) := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial (SpatialIndex s e) K) (TorusRing s e K),
    IsScalarTower.algebraMap_apply L (MvPolynomial (SpatialIndex s e) L) (TorusRing s e L),
    specializeTorus_polynomial, MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]

private theorem specializeTorus_inv :
    specializeTorus s e φ (IsLocalization.Away.invSelf (torusMonomial s e K)) =
      IsLocalization.Away.invSelf (torusMonomial s e L) := by
  apply (IsLocalization.Away.algebraMap_isUnit (S := TorusRing s e L) (torusMonomial s e L)).mul_right_inj.mp
  have h := congrArg (specializeTorus s e φ)
    (IsLocalization.Away.mul_invSelf (S := TorusRing s e K) (torusMonomial s e K))
  rw [map_mul, specializeTorus_polynomial, map_torusMonomial, map_one] at h
  rwa [IsLocalization.Away.mul_invSelf]

private theorem specializeTorus_variable (i : Block e ⊕ Bool) :
    specializeTorus s e φ (spatialVariable s e i) = spatialVariable s e i := by
  cases i with
  | inl i => simp [spatialVariable]
  | inr b => cases b <;> simp [spatialVariable, specializeTorus_inv]

@[simp] theorem specializeTorus_coefficient (c : ℚ →+* K) (p : SignedCoefficients (Block e)) :
    specializeTorus s e φ (spatialCoefficient s e c p) = spatialCoefficient s e (φ.comp c) p := by
  induction p using MvPolynomial.induction_on with
  | C q => simp [spatialCoefficient]
  | add a b ha hb => simp [ha,hb]
  | mul_X a i h =>
    simp only [map_mul, h]
    congr 1
    simp [spatialCoefficient, specializeTorus_variable]

@[simp] theorem specializeTorus_polynomialParameter (c : ℚ →+* K) (z : K)
    (p : Polynomial (SignedCoefficients (Block e))) :
    specializeTorus s e φ (spatialPolynomial s e c z p) = spatialPolynomial s e (φ.comp c) (φ z) p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [ha,hb]
  | monomial i a => simp [spatialPolynomial, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]

/-- Specialize the polar ring as well. Inverting the specialized denominator is
built into the target, so this map exists for every base-field homomorphism. -/
def specializePolar (c : ℚ →+* K) (z : K) (B : Polynomial (SignedCoefficients (Block e))) :
    Localization.Away (spatialPolynomial s e c z B) →+*
      Localization.Away (spatialPolynomial s e (φ.comp c) (φ z) B) :=
  IsLocalization.Away.lift (spatialPolynomial s e c z B)
    (g := (algebraMap _ _).comp (specializeTorus s e φ)) (by
      rw [RingHom.comp_apply, specializeTorus_polynomialParameter]
      exact IsLocalization.Away.algebraMap_isUnit _)

@[simp] theorem specializePolar_algebraMap (c : ℚ →+* K) (z : K)
    (B : Polynomial (SignedCoefficients (Block e))) (a : TorusRing s e K) :
    specializePolar s e φ c z B (algebraMap _ _ a) = algebraMap _ _ (specializeTorus s e φ a) :=
  IsLocalization.Away.lift_eq _ _ _

/-- All iterated algebraic derivatives have the same numerator recurrence as
successive differentiations under the integral sign. -/
theorem iterate_polarDerivative (A B : Polynomial (SignedCoefficients (Block e))) (n : ℕ) :
    ((polarDerivative s e B)^[n] (signedQuotient s e A B)) * (onOpen s e B B)^(n+1) =
      onOpen s e B (blockDerivativeNumerator A B n) := by
  induction n with
  | zero => simpa [blockDerivativeNumerator] using signedQuotient_mul s e A B
  | succ n ih =>
    let D := polarDerivative s e B
    let ι := onOpen s e B
    let a := D^[n] (signedQuotient s e A B)
    let b := ι B
    let p := blockDerivativeNumerator A B n
    change a*b^(n+1) = ι p at ih
    have h := congrArg D ih
    change D (a*b^(n+1)) = D (ι p) at h
    have hp : D (ι p) = ι p.derivative := polarDerivative_onOpen s e B p
    have hb : D b = ι B.derivative := polarDerivative_onOpen s e B B
    rw [D.leibniz, D.leibniz_pow, hp, hb] at h
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
    rw [Function.iterate_succ_apply', blockDerivativeNumerator, map_sub, map_mul, map_mul, map_mul]
    change D a * b^(n+2) = ι p.derivative * b - ι (Polynomial.C (n+1 : SignedCoefficients (Block e))) * ι p * ι B.derivative
    have hc : ι (Polynomial.C (n+1 : SignedCoefficients (Block e))) = n+1 := by simp
    rw [hc, ← ih, ← h]
    ring

section ComplexFiber
variable (ψ : RatFunc ℚ →+* ℂ)
variable (θ : Fin s → UnitAddCircle) (v : (i : Block e) → Fin (i.1.val.2+1) → ℝ)
variable (B : Polynomial (SignedCoefficients (Block e)))

private theorem complexFiber_polynomial (p : Polynomial (SignedCoefficients (Block e))) :
    atChain s e θ v (specializeTorus s e ψ (spatialPolynomial s e RatFunc.C RatFunc.X p)) =
      evaluateOnChain s e p (ψ RatFunc.X) (θ,v) := by
  rw [specializeTorus_polynomialParameter, show ψ.comp RatFunc.C = Rat.castHom ℂ from Subsingleton.elim _ _,
    spatialPolynomial_atChain]

variable (hB : evaluateOnChain s e B (ψ RatFunc.X) (θ,v) ≠ 0)

/-- Genuine point evaluation of the generic polar ring under a field embedding.
The sole spatial condition is nonvanishing of the chosen denominator at the point. -/
def complexFiberValue : PolarRing s e B →+* ℂ :=
  IsLocalization.Away.lift (spatialPolynomial s e RatFunc.C RatFunc.X B)
    (g := (atChain s e θ v).comp (specializeTorus s e ψ)) (by
      rw [RingHom.comp_apply, complexFiber_polynomial]
      exact isUnit_iff_ne_zero.mpr hB)

@[simp] theorem complexFiberValue_onOpen (p : Polynomial (SignedCoefficients (Block e))) :
    complexFiberValue s e ψ θ v B hB (onOpen s e B p) = evaluateOnChain s e p (ψ RatFunc.X) (θ,v) := by
  unfold onOpen complexFiberValue
  rw [RingHom.comp_apply, IsLocalization.Away.lift_eq, RingHom.comp_apply, complexFiber_polynomial]

/-- Evaluation of every generic derivative is exactly the quotient appearing
under the fixed-chain integral of the corresponding analytic derivative. -/
theorem complexFiberValue_iterate (A : Polynomial (SignedCoefficients (Block e))) (n : ℕ) :
    complexFiberValue s e ψ θ v B hB ((polarDerivative s e B)^[n] (signedQuotient s e A B)) =
      evaluateOnChain s e (blockDerivativeNumerator A B n) (ψ RatFunc.X) (θ,v) /
        (evaluateOnChain s e B (ψ RatFunc.X) (θ,v))^(n+1) := by
  apply (eq_div_iff (pow_ne_zero _ hB)).mpr
  have h := congrArg (complexFiberValue s e ψ θ v B hB) (iterate_polarDerivative s e A B n)
  simpa only [map_mul, map_pow, complexFiberValue_onOpen] using h
end ComplexFiber

end
end BinomialPowerSums.HarmonicPeriods.SignedBlockCoordinates
