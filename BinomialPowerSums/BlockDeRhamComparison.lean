import BinomialPowerSums.GenericBlockClass
import BinomialPowerSums.PeriodTranscendentalSpecialization
import BinomialPowerSums.FixedFiberBlock

/-! # Comparison of the cyclic relative de Rham class with its period germ -/

namespace BinomialPowerSums.HarmonicPeriods

open SignedBlockCoordinates RelativeTopDeRham FixedFiber RelativeBox TorusSymbol
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] RelativePeriodAlgebra.rationalParameter

variable (s : ℕ) (e : (Bool × ℕ) →₀ ℕ)
local notation "Pₛ" => MvPolynomial (SpatialIndex s e) (RatFunc ℚ)
local notation "Tₛ" => TorusRing s e (RatFunc ℚ)
local notation "cₛ" => Fintype.card (CubeIndex e)

private def openCharacter (ψ : RatFunc ℚ →+* ℂ) (B : BlockPolynomial e)
    (y : RationalBlockPoint s e) (h : evaluateOnChain s e B (ψ RatFunc.X) y ≠ 0) :
    OpenRing (clearedPole s e B) →+* ℂ :=
  (complexFiberValue s e ψ y.1 y.2 B h).comp (blockOpenEquiv s e B).symm.toRingHom

private theorem openCharacter_polynomial (ψ : RatFunc ℚ →+* ℂ) (B : BlockPolynomial e)
    (y : RationalBlockPoint s e) (h : evaluateOnChain s e B (ψ RatFunc.X) y ≠ 0) (p : Pₛ) :
    openCharacter s e ψ B y h (algebraMap _ _ p) =
      MvPolynomial.eval₂ ψ (chainCoordinates s e y.1 y.2) p := by
  rw [openCharacter, RingHom.comp_apply]
  change complexFiberValue s e ψ y.1 y.2 B h ((blockOpenEquiv s e B).symm (algebraMap _ _ p)) = _
  rw [(blockOpenEquiv s e B).symm.commutes,
    IsScalarTower.algebraMap_apply Pₛ Tₛ (PolarRing s e B), complexFiberValue,
    IsLocalization.Away.lift_eq, RingHom.comp_apply, specializeTorus_polynomial,
    atChain, IsLocalization.Away.lift_eq, MvPolynomial.eval_map]

section Fiber

variable [Algebra (RatFunc ℚ) ℂ]
local notation "ψ" => algebraMap (RatFunc ℚ) ℂ

variable (B : BlockPolynomial e)
  (points : BoxParameter (s + Fintype.card (CubeIndex e)) → RationalBlockPoint s e)
  (hcoords : ∀ (x : BoxParameter (s + Fintype.card (CubeIndex e)))
    (p : MvPolynomial (SpatialIndex s e) (RatFunc ℚ)), FixedFiber.polynomialValue x p =
      MvPolynomial.eval₂ ψ (chainCoordinates s e (points x).1 (points x).2) p)
  (hn : ∀ x ∈ domain (s + Fintype.card (CubeIndex e)),
    evaluateOnChain s e B (ψ RatFunc.X) (points x) ≠ 0)

include hcoords hn in
private theorem clearedPole_regular : FixedFiber.Regular (clearedPole s e B) := by
  intro x hx
  let E := openCharacter s e ψ B (points x) (hn x hx)
  let p := polarPolynomial (clearedPole s e B)
  have hu : IsUnit (E (algebraMap _ (OpenRing (clearedPole s e B)) p)) :=
    (IsLocalization.Away.algebraMap_isUnit p).map E
  have h := isUnit_iff_ne_zero.mp hu
  rw [hcoords]
  exact (openCharacter_polynomial s e ψ B (points x) (hn x hx) p) ▸ h

include hcoords hn in
private theorem character_eq_atPoint (x : BoxParameter (s + cₛ)) (hx : x ∈ domain (s + cₛ)) :
    openCharacter s e ψ B (points x) (hn x hx) =
      FixedFiber.atPoint (clearedPole s e B) x (clearedPole_regular s e B points hcoords hn x hx) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (polarPolynomial (clearedPole s e B)))
  apply RingHom.ext
  intro p
  rw [RingHom.comp_apply, RingHom.comp_apply, FixedFiber.atPoint_map,
    openCharacter_polynomial, hcoords]

include hcoords hn in
private theorem normalized_iterate_on_box (A : BlockPolynomial e) (n : ℕ)
    (hang : ∀ x, angularProduct s cₛ x = ∏ i, circleCoord ((points x).1 i)) :
    FixedFiber.normalizedPeriod (clearedPole s e B) (clearedPole_regular s e B points hcoords hn)
      (((rationalConnection (clearedPole s e B)).deriv^[n]) (signedTopClass s e A B)) =
      ∫ x in domain (s + cₛ), blockJet s A B n (ψ RatFunc.X) (points x) := by
  let C := clearedPole s e B
  let H := clearedPole_regular s e B points hcoords hn
  let G := (polarDerivative s e B)^[n] (signedQuotient s e A B)
  let g := blockOpenEquiv s e B (G * logVolume s e B)
  rw [signedTopClass_iterate]
  change (turnRate^s)⁻¹ * (∫ x in domain (s + cₛ), FixedFiber.value C g x * jac s cₛ x) = _
  have he : EqOn (fun x ↦ FixedFiber.value C g x * jac s cₛ x)
      (fun x ↦ turnRate^s * blockJet s A B n (ψ RatFunc.X) (points x)) (domain (s + cₛ)) := by
    intro x hx
    have hcomp := character_eq_atPoint s e B points hcoords hn x hx
    have hc := complexFiberValue_logVolume_mul s e ψ (points x).1 (points x).2 B (hn x hx)
    have hG := complexFiberValue_iterate s e ψ (points x).1 (points x).2 B (hn x hx) A n
    change FixedFiber.value (clearedPole s e B) g x * jac s cₛ x = _
    rw [FixedFiber.value_eq _ _ _ (H x hx), ← hcomp, jac_eq, hang]
    change ((complexFiberValue s e ψ (points x).1 (points x).2 B (hn x hx))
      ((blockOpenEquiv s e B).symm (blockOpenEquiv s e B (G * logVolume s e B)))) * _ = _
    rw [AlgEquiv.symm_apply_apply, map_mul]
    rw [show (complexFiberValue s e ψ (points x).1 (points x).2 B (hn x hx) G) =
      blockJet s A B n (ψ RatFunc.X) (points x) from by simpa only [blockJet, evaluateOnChain, Polynomial.eval₂_pow] using hG]
    linear_combination turnRate^s * blockJet s A B n (ψ RatFunc.X) (points x) * hc
  rw [setIntegral_congr_fun (show MeasurableSet (domain (s + cₛ)) from measurableSet_Icc) he,
    integral_const_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact pow_ne_zero _ (by simp [turnRate, Real.pi_ne_zero])


/-- On a regular fiber, the normalized evaluation of every derivative of the
relative de Rham class is the corresponding integral on the paper's chain. -/
theorem normalizedPeriod_blockJet (A : BlockPolynomial e)
    (hr : ∀ y, OnBlockChain y → evaluateOnChain s e B (ψ RatFunc.X) y ≠ 0) :
    ∃ H : FixedFiber.Regular (clearedPole s e B), ∀ n : ℕ,
      FixedFiber.normalizedPeriod (clearedPole s e B) H
        (((rationalConnection (clearedPole s e B)).deriv^[n]) (signedTopClass s e A B)) =
      ∫ y, blockJet s A B n (ψ RatFunc.X) y ∂(torusHaar (Fin s)).prod (blockMeasure e) := by
  let f := FixedFiber.boxToBlock s e
  have hp (x : BoxParameter (s+Fintype.card (CubeIndex e)))
      (p : MvPolynomial (SpatialIndex s e) (RatFunc ℚ)) :=
    FixedFiber.polynomialValue_boxToBlock s e p x
  have hn (x) (hx : x ∈ domain (s+Fintype.card (CubeIndex e))) :=
    hr (f x) (FixedFiber.boxToBlock_onChain s e x hx)
  refine ⟨clearedPole_regular s e B f hp hn,fun n ↦ ?_⟩
  rw [normalized_iterate_on_box s e B f hp hn A n (FixedFiber.angularProduct_boxToBlock s e)]
  apply FixedFiber.integral_boxToBlock s e
  exact (continuous_evaluateOnChain s e _ _).measurable.div (continuous_evaluateOnChain s e _ _).measurable

end Fiber

/-- Any rational differential relation on the relative de Rham class of a
regular block annihilates the analytic germ of its original-variable period. -/
theorem block_deRham_kernel_le_period_kernel (A B : BlockPolynomial e) {z₀ : ℂ}
    (hreg : ∀ y, OnBlockChain y → evaluateOnChain s e B z₀ y ≠ 0) :
    LinearMap.ker (classJetMap (rationalConnection (clearedPole s e B)) (signedTopClass s e A B)) ≤
      LinearMap.ker (periodJetMap s A B z₀) := by
  apply classJetMap_ker_le_of_fixed_fibers _ _ s A B hreg
  filter_upwards [(regular_block_neighborhood s e B hreg).filter_mono nhdsWithin_le_nhds] with z hz
  intro ht
  let φ := transcendentalParameterEmbedding z ht
  let := φ.toAlgebra
  have hX : algebraMap (RatFunc ℚ) ℂ RatFunc.X = z := by
    change transcendentalParameterEmbedding z ht RatFunc.X = z
    rw [transcendentalParameterEmbedding_apply]
    exact RatFunc.eval_X _ _
  obtain ⟨H,h⟩ := normalizedPeriod_blockJet s e B A (fun y hy ↦ hX ▸ hz y hy)
  let L := FixedFiber.normalizedPeriod (clearedPole s e B) H
  refine ⟨L.toAddMonoidHom,?_,?_⟩
  · intro c x
    exact L.map_smul c x
  · intro n
    exact hX ▸ h n

/-- The cyclic module generated by the explicit algebraic relative class
surjects horizontally onto the cyclic module of the analytic period germ. -/
theorem block_deRham_horizontal_surjection (A B : BlockPolynomial e) {z₀ : ℂ}
    (hreg : ∀ y, OnBlockChain y → evaluateOnChain s e B z₀ y ≠ 0) :
    let C := rationalConnection (clearedPole s e B)
    let v := signedTopClass s e A B
    let J := periodJetMap s A B z₀
    ∃ (E : PeriodSubquotient.Connection (RatFunc ℚ) J.range) (L : C.cyclic v →ₗ[RatFunc ℚ] J.range),
      Function.Surjective L ∧
      (∀ a, L ⟨classJetMap C v a, classJetMap_range C v ▸ ⟨a,rfl⟩⟩ = J.rangeRestrict a) ∧
      (∀ x, L ((C.restrictCyclic v).deriv x) = E.deriv (L x)) ∧
      E.cyclic (J.rangeRestrict (Finsupp.single 0 1)) = ⊤ :=
  cyclic_period_of_class_relations _ _ s A B hreg (block_deRham_kernel_le_period_kernel s e A B hreg)

end
end BinomialPowerSums.HarmonicPeriods
