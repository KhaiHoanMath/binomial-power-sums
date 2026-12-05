import BinomialPowerSums.BlockPeriodSpecialization
import BinomialPowerSums.OrdinaryRegularPeriod

/-! # The relative volume class of the actual period integrand

The polar denominator is cleared of angular powers to obtain a principal
open in polynomial coordinates. On it, the coefficient of the coordinate
volume form is the signed or ordinary block quotient divided by the product
of all torus coordinates. That product is constant under parameter variation.
-/

namespace BinomialPowerSums.HarmonicPeriods.SignedBlockCoordinates
open MvPolynomial RelativePeriodAlgebra
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
local instance : Differential (RatFunc ℚ) := rationalParameter

variable (s : ℕ) (e : (Bool × ℕ) →₀ ℕ)
local notation "Pₛ" => MvPolynomial (SpatialIndex s e) (RatFunc ℚ)
local notation "Tₛ" => TorusRing s e (RatFunc ℚ)
local notation "Bₑ" => Polynomial (SignedCoefficients (Block e))

/-- Clear the torus monomial in the Laurent denominator of the block. -/
def clearedPole (B : Bₑ) : Pₛ :=
  (IsLocalization.Away.sec (torusMonomial s e (RatFunc ℚ)) (spatialPolynomial s e RatFunc.C RatFunc.X B)).1

/-- Identify the twice-localized block ring with the single principal open. -/
def blockOpenEquiv (B : Bₑ) : PolarRing s e B ≃ₐ[Pₛ] RelativeTopDeRham.OpenRing (clearedPole s e B) :=
  RelativeTopDeRham.iteratedOpenEquiv (spatialPolynomial s e RatFunc.C RatFunc.X B)

/-- A ring map commuting with derivations on a set of localized generators commutes everywhere. -/
private theorem localization_commute {R A S : Type*} [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] (M : Submonoid R) [IsLocalization M A] (f : A →+* S)
    (d : Derivation ℤ A A) (D : Derivation ℤ S S)
    (h : ∀ r : R, D (f (algebraMap R A r)) = f (d (algebraMap R A r))) (a : A) :
    D (f a) = f (d a) := by
  obtain ⟨⟨p,q⟩,ht⟩ := IsLocalization.surj M a
  change a * algebraMap R A q.val = algebraMap R A p at ht
  have h1 := congrArg D (congrArg f ht)
  have h2 := congrArg f (congrArg d ht)
  simp only [map_mul, D.leibniz, smul_eq_mul, h] at h1
  simp only [d.leibniz, smul_eq_mul, map_add, map_mul] at h2
  exact ((IsLocalization.map_units A q).map f).mul_right_inj.mp (add_left_cancel (h1.trans h2.symm))

/-- The principal-open comparison intertwines parameter differentiation. -/
theorem blockOpenEquiv_derivative (B : Bₑ) (a : PolarRing s e B) :
    parameterDerivative (RelativeTopDeRham.polarPolynomial (clearedPole s e B)) (blockOpenEquiv s e B a) =
      blockOpenEquiv s e B (polarDerivative s e B a) := by
  let E := blockOpenEquiv s e B
  let D := parameterDerivative (RelativeTopDeRham.polarPolynomial (clearedPole s e B))
  let d := parameterDerivative (torusMonomial s e (RatFunc ℚ))
  let f := E.toRingHom.comp (algebraMap Tₛ (PolarRing s e B))
  have hpoly (p : Pₛ) : f (algebraMap Pₛ Tₛ p) = algebraMap Pₛ _ p := by
    change E (algebraMap Tₛ _ (algebraMap Pₛ Tₛ p)) = _
    rw [← IsScalarTower.algebraMap_apply Pₛ Tₛ _]
    exact E.commutes p
  have htor (t : Tₛ) : D (f t) = f (d t) := by
    apply localization_commute (Submonoid.powers (torusMonomial s e (RatFunc ℚ)))
    intro p
    rw [hpoly, show D (algebraMap Pₛ _ p) = algebraMap Pₛ _ (coefficientDerivative p) from
      parameterDerivative_polynomial _ p, show d (algebraMap Pₛ _ p) = algebraMap Pₛ _ (coefficientDerivative p) from
      parameterDerivative_polynomial _ p, hpoly]
  change D (E.toRingHom a) = E.toRingHom (polarDerivative s e B a)
  apply localization_commute (Submonoid.powers (spatialPolynomial s e RatFunc.C RatFunc.X B))
  intro t
  rw [polarDerivative, liftEtale_algebraMap]
  exact htor t

/-- The factor converting logarithmic torus volume to ordinary coordinate volume. -/
def logVolume (B : Bₑ) : PolarRing s e B :=
  algebraMap Tₛ _ (IsLocalization.Away.invSelf (torusMonomial s e (RatFunc ℚ)))

private theorem logVolume_fixed (B : Bₑ) : polarDerivative s e B (logVolume s e B) = 0 := by
  let t := torusMonomial s e (RatFunc ℚ)
  let d := parameterDerivative t
  have ht : coefficientDerivative t = 0 := torusMonomial_fixed s e
  have hinv : d (IsLocalization.Away.invSelf t) = 0 := by
    rw [d.leibniz_of_mul_eq_one (b := algebraMap _ _ t) (by rw [mul_comm, IsLocalization.Away.mul_invSelf])]
    simp [d, ht]
  change liftEtale _ d (algebraMap Tₛ _ (IsLocalization.Away.invSelf t)) = 0
  rw [liftEtale_algebraMap, hinv, map_zero]

/-- On every specialized torus point, the algebraic logarithmic volume factor
cancels the product of angular coordinates in the analytic Jacobian. -/
theorem complexFiberValue_logVolume_mul (ψ : RatFunc ℚ →+* ℂ) (θ : Fin s → UnitAddCircle)
    (v : (i : Block e) → Fin (i.1.val.2+1) → ℝ) (B : Bₑ)
    (hB : evaluateOnChain s e B (ψ RatFunc.X) (θ,v) ≠ 0) :
    complexFiberValue s e ψ θ v B hB (logVolume s e B) * (∏ i, TorusSymbol.circleCoord (θ i)) = 1 := by
  let T := torusMonomial s e (RatFunc ℚ)
  let a : PolarRing s e B := algebraMap Tₛ _ (algebraMap Pₛ Tₛ T)
  let F := complexFiberValue s e ψ θ v B hB
  have ha : F a = ∏ i, TorusSymbol.circleCoord (θ i) := by
    unfold F a complexFiberValue
    rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, specializeTorus_polynomial, atChain, IsLocalization.Away.lift_eq]
    simp [T, torusMonomial, chainCoordinates]
  have hinv : logVolume s e B * a = 1 := by
    unfold logVolume a
    rw [← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have h := congrArg F hinv
  simpa only [map_mul, ha, map_one] using h

/-- The top class of the actual block quotient multiplied by the logarithmic volume form. -/
def signedTopClass (A B : Bₑ) : RelativeTopDeRham.OpenTop (clearedPole s e B) :=
  RelativeTopDeRham.topClass _ _ (blockOpenEquiv s e B (signedQuotient s e A B * logVolume s e B))

/-- Parameter derivatives of the relative class are represented by the derivatives
of the actual block quotient with the same logarithmic volume form. -/
theorem signedTopClass_iterate (A B : Bₑ) (n : ℕ) :
    (RelativeTopDeRham.rationalConnection (clearedPole s e B)).deriv^[n] (signedTopClass s e A B) =
     RelativeTopDeRham.topClass _ _ (blockOpenEquiv s e B
       ((polarDerivative s e B)^[n] (signedQuotient s e A B) * logVolume s e B)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' (polarDerivative s e B)]
    change RelativeTopDeRham.topClass _ _ (parameterDerivative _ (blockOpenEquiv s e B _)) = _
    rw [blockOpenEquiv_derivative, Derivation.leibniz, logVolume_fixed, smul_zero, zero_add, smul_eq_mul, mul_comm]

/-- The same algebraic realization applies to the ordinary companion blocks.
Their analytic disk has radius `2⁻⁽ˢ⁺¹⁾`, in the original variable. -/
theorem ordinary_block_realization (e : (Bool × ℕ) →₀ ℕ) :
    ∃ A B : Polynomial (SignedCoefficients (Block e)),
      (∀ s n, ((polarDerivative s e B)^[n] (signedQuotient s e A B)) * (onOpen s e B B)^(n+1) =
        onOpen s e B (blockDerivativeNumerator A B n)) ∧
      ∀ (s : ℕ) (z : ℂ), (2:ℝ)^(s+1)*‖z‖ < 1 →
        (∀ x : (Fin s → UnitAddCircle) × ((i : Block e) → Fin (i.1.val.2+1) → ℝ),
          (∀ i k, x.2 i k ∈ Set.Icc (0:ℝ) 1) →
            atChain s e x.1 x.2 (spatialPolynomial s e (Rat.castHom ℂ) z B) ≠ 0) ∧
        (∫ x, atChain s e x.1 x.2 (spatialPolynomial s e (Rat.castHom ℂ) z A) /
          atChain s e x.1 x.2 (spatialPolynomial s e (Rat.castHom ℂ) z B)
          ∂(TorusSymbol.torusHaar (Fin s)).prod (blockMeasure e)) = rationalBlockPeriod s e z z := by
  obtain ⟨A,B,h⟩ := ordinary_regular_block e
  refine ⟨A,B,fun s n => iterate_polarDerivative s e A B n, ?_⟩
  intro s z hz
  simpa only [spatialPolynomial_atChain] using h s z hz

end
end BinomialPowerSums.HarmonicPeriods.SignedBlockCoordinates
