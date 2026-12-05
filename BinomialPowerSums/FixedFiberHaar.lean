import BinomialPowerSums.FixedFiberPeriod
import BinomialPowerSums.TorusMoments
import BinomialPowerSums.HarmonicPeriods

/-! # From the angular box to the product Haar–cube chain

The circle map uses a full turn on each angular unit interval. Its
pushforward is normalized Haar measure, including the empty product.
-/

namespace BinomialPowerSums.RelativeTopDeRham.FixedFiber

open HarmonicPeriods HarmonicPeriods.RelativeBox TorusSymbol MeasureTheory Set MvPolynomial AddCircle
open scoped BigOperators

noncomputable section

variable {t c : ℕ} {K : Type*} [Field K] [Algebra K ℂ]
local notation "I" => Index t c
local notation "S" => MvPolynomial (Index t c) K
local notation "d" => (t+c)

abbrev Chain (t c : ℕ) := (Fin t → UnitAddCircle) × BoxParameter c

def boxToChain (t c : ℕ) (x : BoxParameter (t+c)) : Chain t c :=
  (fun i ↦ (x (number t c (.inl i)) : UnitAddCircle), fun i ↦ x (number t c (.inr i)))

private theorem domain_measure (n : ℕ) :
    (volume.restrict (domain n) : Measure (BoxParameter n)) =
      Measure.pi (fun _ : Fin n ↦ volume.restrict (Icc (0 : ℝ) 1)) := by
  rw [domain, ← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  rfl

theorem boxToChain_measurePreserving :
    MeasurePreserving (boxToChain t c) (volume.restrict (domain d))
      ((torusHaar (Fin t)).prod (volume.restrict (cube c))) := by
  let m := volume.restrict (Icc (0:ℝ) 1)
  have hunit : MeasurePreserving ((↑) : ℝ → UnitAddCircle) m haarAddCircle := by
    have h := UnitAddCircle.measurePreserving_mk (0:ℝ)
    rw [zero_add, Measure.restrict_congr_set Ioc_ae_eq_Icc,
      AddCircle.volume_eq_smul_haarAddCircle] at h
    simpa [m] using h
  have ha := measurePreserving_pi (fun _ : Fin t ↦ m)
    (fun _ : Fin t ↦ (haarAddCircle : Measure UnitAddCircle)) (fun _ ↦ hunit)
  have h1 := (measurePreserving_piCongrLeft (fun _ : Fin d ↦ m) (number t c)).symm
  have h2 := measurePreserving_sumPiEquivProdPi (fun _ : I ↦ m)
  have h3 := ha.prod (MeasurePreserving.id (Measure.pi (fun _ : Fin c ↦ m)))
  have h := h3.comp (h2.comp h1)
  have hc : cube c = domain c := pi_univ_Icc 0 1
  rw [hc, domain_measure, domain_measure]
  exact h

theorem integral_boxToChain (f : Chain t c → ℂ) (hf : Measurable f) :
    (∫ x in domain d, f (boxToChain t c x)) =
    ∫ z, f z ∂((torusHaar (Fin t)).prod (volume.restrict (cube c))) := by
  have h := boxToChain_measurePreserving (t := t) (c := c)
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

/-- Complex algebraic coordinates on the normalized Haar–cube chain. -/
def mixedCoordinates (z : Chain t c) : I → ℂ :=
  Sum.elim (fun i ↦ circleCoord (z.1 i)) (fun i ↦ (z.2 i : ℂ))

def mixedValue (p : S) (z : Chain t c) : ℂ :=
  eval₂ (algebraMap K ℂ) (mixedCoordinates z) p

private theorem chart_eq_mixed (x : BoxParameter d) (i : I) :
    chartValue (parameter (angles t c)) x (number t c i) = mixedCoordinates (boxToChain t c x) i := by
  cases i with
  | inl j =>
    change parameter _ _ _ = fourier 1 ((x (number t c (.inl j)) : ℝ) : UnitAddCircle)
    simp only [parameter,angular_inl,if_true, fourier_coe_apply, Int.cast_one, Complex.ofReal_one,
      mul_one,div_one,turnRate]
  | inr j => simp only [chartValue, parameter, angular_inr, if_false, mixedCoordinates, boxToChain, Sum.elim_inr]

theorem polynomialValue_eq_mixed (p : S) (x : BoxParameter d) :
    polynomialValue x p = mixedValue p (boxToChain t c x) := by
  change eval _ (rename (number t c) (MvPolynomial.map _ p)) = _
  rw [eval_rename,eval_map]
  apply congrArg (fun coords ↦ eval₂ (algebraMap K ℂ) coords p)
  funext i
  exact chart_eq_mixed x i

private theorem mixedValue_continuous (p : S) : Continuous (mixedValue p) := by
  have hc (i : I) : Continuous (fun z : Chain t c ↦ mixedCoordinates z i) := by
    cases i with
    | inl j => exact (fourier 1).continuous.comp ((continuous_apply j).comp continuous_fst)
    | inr j => exact Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd)
  change Continuous (fun z ↦ eval₂ (algebraMap K ℂ) (mixedCoordinates z) p)
  induction p using MvPolynomial.induction_on with
  | C k => simpa only [eval₂_C] using (continuous_const : Continuous fun _ : Chain t c ↦ algebraMap K ℂ k)
  | add p q hp hq => simpa only [eval₂_add] using hp.fun_add hq
  | mul_X p i hp => simpa only [eval₂_mul,eval₂_X] using hp.fun_mul (hc i)

/-- Evaluation of a localized density using the quotient supplied by its
localization. It agrees with pointwise algebraic evaluation on the regular chain. -/
def mixedAlgebraValue (B : S) (g : OpenRing B) (z : Chain t c) : ℂ :=
  let e := IsLocalization.Away.sec (polarPolynomial B) g
  mixedValue e.1 z / mixedValue ((polarPolynomial B)^e.2) z

theorem mixedAlgebraValue_eq_lift (B : S) (g : OpenRing B) (z : Chain t c)
    (hz : mixedValue (polarPolynomial B) z ≠ 0) :
    mixedAlgebraValue B g z = IsLocalization.Away.lift (polarPolynomial B)
      (g := eval₂Hom (algebraMap K ℂ) (mixedCoordinates z)) (isUnit_iff_ne_zero.mpr hz) g := by
  let L : OpenRing B →+* ℂ := IsLocalization.Away.lift (polarPolynomial B)
    (g := eval₂Hom (algebraMap K ℂ) (mixedCoordinates z)) (isUnit_iff_ne_zero.mpr hz)
  have hc (q : S) : L (algebraMap _ _ q) = mixedValue q z := IsLocalization.Away.lift_eq _ _ _
  have he := congrArg L (IsLocalization.Away.sec_spec (polarPolynomial B) g)
  simp only [map_mul,hc] at he
  apply (div_eq_iff ?_).mpr he.symm
  unfold mixedValue
  rw [eval₂_pow]
  exact pow_ne_zero _ hz

/-- On the original product chain, a regular ordinary-coordinate density
acquires the product of its angular coordinates. The constant normalization
has already absorbed all copies of 2πi. -/
theorem normalizedPeriod_topClass_haar (B : S) (hB : Regular B) (g : OpenRing B) :
    normalizedPeriod B hB (topClass (coordinate B)
        (RelativePeriodAlgebra.fiberDerivative (polarPolynomial B)) g) =
      ∫ z : Chain t c, mixedAlgebraValue B g z * ∏ i, circleCoord (z.1 i)
        ∂((torusHaar (Fin t)).prod (volume.restrict (cube c))) := by
  change (turnRate^t)⁻¹ * (periodLinear B hB (topClass _ _ g)) = _
  rw [periodLinear_class]
  let F (z : Chain t c) := mixedAlgebraValue B g z * ∏ i, circleCoord (z.1 i)
  have hF : Measurable F := by
    let s := IsLocalization.Away.sec (polarPolynomial B) g
    apply ((mixedValue_continuous s.1).measurable.div
      (mixedValue_continuous ((polarPolynomial B)^s.2)).measurable).mul
    exact Finset.measurable_prod _ (fun i _ ↦
      ((fourier 1).continuous.comp ((continuous_apply i).comp continuous_fst)).measurable)
  have hv : ∀ x, value B g x = mixedAlgebraValue B g (boxToChain t c x) := by
    intro x
    simp only [value,mixedAlgebraValue,polynomialValue_eq_mixed]
  have htorus (x : BoxParameter d) : angularProduct t c x = ∏ i, circleCoord ((boxToChain t c x).1 i) := by
    apply Finset.prod_congr rfl
    intro i _
    exact chart_eq_mixed x (.inl i)
  have hrow : (fun x ↦ value B g x * jac t c x) = (fun x ↦ turnRate^t * F (boxToChain t c x)) := by
    funext x
    rw [jac_eq, hv, htorus]
    unfold F
    ring
  rw [hrow, integral_const_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero t (by simp [turnRate, Real.pi_ne_zero])),
    one_mul]
  exact integral_boxToChain F hF

/-- The normalized algebraic period is exactly the integral on the original
product of Haar measure on the real torus and Lebesgue measure on the cube. -/
theorem normalizedPeriod_rationalTopClass_haar (N B : S) (hB : Regular B) :
    normalizedPeriod B hB (rationalTopClass N B) =
      ∫ z, mixedValue N z / mixedValue B z
        ∂((torusHaar (Fin t)).prod (volume.restrict (cube c))) := by
  rw [normalizedPeriod_rationalTopClass]
  simp only [polynomialValue_eq_mixed]
  exact integral_boxToChain _ ((mixedValue_continuous N).measurable.div (mixedValue_continuous B).measurable)

end
end BinomialPowerSums.RelativeTopDeRham.FixedFiber
