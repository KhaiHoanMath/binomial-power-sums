import BinomialPowerSums.RelativeTopDeRham
import BinomialPowerSums.RationalCoordinateStokes

/-! # Evaluation of localized relative forms on the torus–cube chain -/

namespace BinomialPowerSums.RelativeTopDeRham.FixedFiber

open HarmonicPeriods HarmonicPeriods.RelativeBox RelativePeriodAlgebra MvPolynomial MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

variable {t c : ℕ} {K : Type*} [Field K] [Algebra K ℂ]
local notation "I" => Index t c
local notation "S" => MvPolynomial (Index t c) K
local notation "d" => (t+c)

abbrev number (t c : ℕ) : Index t c ≃ Fin (t+c) := finSumFinEquiv

def angles (t c : ℕ) : Finset (Fin (t+c)) :=
  Finset.univ.image fun i : Fin t ↦ number t c (.inl i)

@[simp] theorem angular_inl (i : Fin t) : number t c (.inl i) ∈ angles t c :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

@[simp] theorem angular_inr (i : Fin c) : number t c (.inr i) ∉ angles t c := by
  rintro h
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
  cases (number t c).injective hj

/-- Reindex and specialize the coefficients to the chosen complex fiber. -/
def specialize : S →+* Poly d :=
  (MvPolynomial.rename (number t c) : MvPolynomial I ℂ →ₐ[ℂ] Poly d).toRingHom.comp
    (MvPolynomial.map (algebraMap K ℂ))

private theorem specialize_partial (i : I) (p : S) :
    pderiv (number t c i) (specialize p) = specialize (pderiv i p) := by
  change pderiv _ (rename _ (MvPolynomial.map _ p)) = rename _ (MvPolynomial.map _ _)
  rw [pderiv_rename (number t c).injective, pderiv_map]

/-- Evaluation of the algebraic coordinates at a point of the normalized box. -/
def polynomialValue (x : BoxParameter d) : S →+* ℂ :=
  (eval (chartValue (parameter (angles t c)) x)).comp specialize

/-- The Jacobian of the product of the angular and interval parametrizations. -/
def jac (t c : ℕ) (x : BoxParameter (t+c)) : ℂ := ∏ j, speed (angles t c) j (x j)

def Regular (B : S) : Prop := ∀ x ∈ domain d, polynomialValue x (polarPolynomial B) ≠ 0

/-- Localized evaluation at a point away from the polar divisor. -/
def atPoint (B : S) (x : BoxParameter d) (hx : polynomialValue x (polarPolynomial B) ≠ 0) :
    OpenRing B →+* ℂ := IsLocalization.Away.lift (polarPolynomial B) (isUnit_iff_ne_zero.mpr hx)

@[simp] theorem atPoint_map (B p : S) (x : BoxParameter d)
    (hx : polynomialValue x (polarPolynomial B) ≠ 0) :
    atPoint B x hx (algebraMap _ _ p) = polynomialValue x p :=
  IsLocalization.Away.lift_eq _ _ _

@[simp] theorem atPoint_smul (B : S) (a : K) (f : OpenRing B) (x : BoxParameter d)
    (hx : polynomialValue x (polarPolynomial B) ≠ 0) :
    atPoint B x hx (a • f) = a • atPoint B x hx f := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def, IsScalarTower.algebraMap_apply K S (OpenRing B),
    atPoint_map]
  congr 1
  change (eval _) (rename _ (MvPolynomial.map _ (C a))) = _
  simp

/-- The smooth numerator/denominator representative chosen by the localization. -/
def value (B : S) (f : OpenRing B) (x : BoxParameter d) : ℂ :=
  let v := IsLocalization.Away.sec (polarPolynomial B) f
  polynomialValue x v.1 / polynomialValue x ((polarPolynomial B)^v.2)

theorem value_eq (B : S) (f : OpenRing B) (x : BoxParameter d)
    (hx : polynomialValue x (polarPolynomial B) ≠ 0) : value B f x = atPoint B x hx f := by
  let e := IsLocalization.Away.sec (polarPolynomial B) f
  have h := congrArg (atPoint B x hx) (IsLocalization.Away.sec_spec (polarPolynomial B) f)
  simp only [map_mul, atPoint_map] at h
  apply (div_eq_iff ?_).mpr h.symm
  rw [map_pow]
  exact pow_ne_zero _ hx

theorem quotient_partial (B P Q : S) (i : I) (g : OpenRing B)
    (hg : g * algebraMap _ _ Q = algebraMap _ _ P) (x : BoxParameter d)
    (hx : polynomialValue x (polarPolynomial B) ≠ 0) (hQ : polynomialValue x Q ≠ 0) :
    atPoint B x hx (fiberDerivative (polarPolynomial B) i g) =
      rationalPartial (specialize P) (specialize Q) (number t c i) (chartValue (parameter (angles t c)) x) := by
  have h := congrArg (atPoint B x hx) (quotient_rule (fiberDerivative (polarPolynomial B) i) hg)
  simp only [map_pow, map_mul, map_sub, fiberDerivative_algebraMap, atPoint_map] at h
  unfold rationalPartial
  rw [specialize_partial, specialize_partial]
  change _ = (polynomialValue x (pderiv i P) * polynomialValue x Q -
    polynomialValue x P * polynomialValue x (pderiv i Q)) / (polynomialValue x Q)^2
  exact (eq_div_iff (pow_ne_zero 2 hQ)).mpr (by convert h using 1 <;> ring)

theorem smooth_value (B : S) (f : OpenRing B) (x : BoxParameter d)
    (hx : polynomialValue x (polarPolynomial B) ≠ 0) : ContDiffAt ℝ ∞ (value B f) x := by
  let e := IsLocalization.Away.sec (polarPolynomial B) f
  have hn : polynomialValue x ((polarPolynomial B)^e.2) ≠ 0 := by
    rw [map_pow]; exact pow_ne_zero _ hx
  change ContDiffAt ℝ ∞ (fun y ↦ (eval (chartValue _ y) (specialize e.1)) /
    (eval (chartValue _ y) (specialize ((polarPolynomial B)^e.2)))) x
  simp only [div_eq_mul_inv]
  exact ((contDiff_eval_chart _ (contDiff_parameter _) _).contDiffAt).mul
    ((contDiff_eval_chart _ (contDiff_parameter _) _).contDiffAt.inv hn)

theorem integrable_density (B : S) (hB : Regular B) (f : OpenRing B) :
    IntegrableOn (fun x ↦ value B f x * jac t c x) (domain d) := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  intro x hx
  have hj : ContDiffAt ℝ ∞ (jac t c) x :=
    contDiffAt_prod fun j _ ↦ ((contDiff_speed _ j).comp (contDiff_apply ℝ ℝ j)).contDiffAt
  exact ((smooth_value B f x (hB x hx)).mul hj).continuousAt.continuousWithinAt

omit [Algebra K ℂ] in
private theorem represented_primitive (B : S) (g : I → OpenRing B)
    (hg : RelativePrimitive (coordinate B) g) :
    ∃ P Q : I → S,
      (∀ i, g i * algebraMap _ _ (Q i) = algebraMap _ _ (P i)) ∧
      (∀ i, ∃ k : ℕ, Q i = polarPolynomial B ^ k) ∧
      ∀ j : Fin c, X (.inr j) * (1-X (.inr j)) ∣ P (.inr j) := by
  obtain ⟨f,hf⟩ := (relativePrimitive_iff (coordinate B) g).mp hg
  let e i := IsLocalization.Away.sec (polarPolynomial B) (f i)
  refine ⟨fun i ↦ faceFactor (fun k : I ↦ (X k : S)) i * (e i).1,
    fun i ↦ (polarPolynomial B)^(e i).2, ?_, fun i ↦ ⟨_, rfl⟩,
    fun j ↦ dvd_mul_right _ _⟩
  intro i
  have hfac : algebraMap S (OpenRing B) (faceFactor (fun k : I ↦ (X k : S)) i) =
      faceFactor (coordinate B) i := by
    cases i <;> simp [faceFactor, coordinate]
  rw [hf i, mul_assoc, IsLocalization.Away.sec_spec, map_mul, hfac]

private theorem specialize_X (i : I) : specialize (X i : S) = X (number t c i) := by
  simp [specialize]

/-- The product of the torus coordinates on the normalized chain. -/
def angularProduct (t c : ℕ) (x : BoxParameter (t+c)) : ℂ :=
  ∏ i : Fin t, parameter (angles t c) (number t c (.inl i)) (x (number t c (.inl i)))

private theorem angularProduct_ne_zero (x : BoxParameter d) : angularProduct t c x ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  change (if number t c (.inl i) ∈ angles t c then Complex.exp _ else _) ≠ 0
  rw [if_pos (angular_inl i)]
  exact Complex.exp_ne_zero _

private theorem value_polar (B : S) (x : BoxParameter d) :
    polynomialValue x (polarPolynomial B) = polynomialValue x B * angularProduct t c x := by
  rw [polarPolynomial, map_mul, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change (eval _) (specialize (X _ : S)) = _
  rw [specialize_X, eval_X]
  rfl

/-- Regularity of the chosen denominator suffices because the circle coordinates are units. -/
theorem regular_of_denominator (B : S)
    (hB : ∀ x ∈ domain d, polynomialValue x B ≠ 0) : Regular B := by
  intro x hx
  rw [value_polar]
  exact mul_ne_zero (hB x hx) (angularProduct_ne_zero x)

/-- The box Jacobian is the angular product multiplied by one full turn per circle. -/
theorem jac_eq (x : BoxParameter d) :
    jac t c x = turnRate^t * angularProduct t c x := by
  unfold jac angularProduct
  rw [← (number t c).prod_comp (fun j ↦ speed (angles t c) j (x j)), Fintype.prod_sum_type]
  simp only [speed, parameter, angular_inl, angular_inr, if_true, if_false,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- The ordinary-coordinate Jacobian cancels the logarithmic torus factors
in the algebraic density, with the factor (2πi)^t remaining. -/
theorem value_rationalDensity_mul_jac (N B : S) (x : BoxParameter d)
    (hx : polynomialValue x (polarPolynomial B) ≠ 0) :
    value B (rationalDensity N B) x * jac t c x =
      turnRate^t * (polynomialValue x N / polynomialValue x B) := by
  have he := congrArg (atPoint B x hx) (polar_mul_rationalDensity N B)
  simp only [map_mul, atPoint_map] at he
  have h := (eq_div_iff hx).mpr ((mul_comm _ _).trans he)
  rw [value_eq _ _ _ hx, h, value_polar, jac_eq]
  have hp := angularProduct_ne_zero (t := t) (c := c) x
  rw [value_polar] at hx
  have hb := left_ne_zero_of_mul hx
  field_simp [hp, hb]

/-- Every exact algebraic top form has zero integral. The denominator of
each localized primitive can be taken to be a power of the fixed polar
polynomial, which is nonzero all along the closed parameter chain. -/
theorem integral_exact (B : S) (hB : Regular B) (g : I → OpenRing B)
    (hg : RelativePrimitive (coordinate B) g) :
    (∫ x in domain d, value B (∑ i, fiberDerivative (polarPolynomial B) i (g i)) x *
      jac t c x) = 0 := by
  obtain ⟨P,Q,hPQ,hpow,hface⟩ := represented_primitive B g hg
  let e := number t c
  let N (i : Fin d) := specialize (P (e.symm i))
  let M (i : Fin d) := specialize (Q (e.symm i))
  have hQ (i : I) (x : BoxParameter d) (hx : x ∈ domain d) : polynomialValue x (Q i) ≠ 0 := by
    obtain ⟨k,hk⟩ := hpow i
    rw [hk, map_pow]
    exact pow_ne_zero k (hB x hx)
  have hN : ∀ j ∉ angles t c, X j ∣ N j ∧ 1-X j ∣ N j := by
    intro j hj
    obtain ⟨i,rfl⟩ := e.surjective j
    cases i with
    | inl i => exact (hj (angular_inl i)).elim
    | inr i =>
      obtain ⟨a,ha⟩ := hface i
      have h : X (e (.inr i)) * (1-X (e (.inr i))) ∣ N (e (.inr i)) := by
        refine ⟨specialize a, ?_⟩
        simp only [N, Equiv.symm_apply_apply, ha, map_mul, map_sub, map_one, specialize_X, e]
      exact (faceFactor_dvd_iff _ _).mp h
  let y := chartValue (parameter (angles t c))
  have hM : ∀ i x, x ∈ domain d → eval (y x) (M i) ≠ 0 :=
    fun i x hx ↦ hQ (e.symm i) x hx
  have he : EqOn (fun x ↦ value B (∑ i, fiberDerivative (polarPolynomial B) i (g i)) x * jac t c x)
    (fun x ↦ (∑ j, rationalPartial (N j) (M j) j (y x)) *
      ∏ j, speed (angles t c) j (x j)) (domain d) := by
    intro x hx
    dsimp only
    rw [value_eq _ _ _ (hB x hx), map_sum]
    congr 1
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [N,M,Equiv.symm_apply_apply,y,e] using quotient_partial B (P i) (Q i) i (g i) (hPQ i)
      x (hB x hx) (hQ i x hx)
  rw [setIntegral_congr_fun (show MeasurableSet (domain d) from measurableSet_Icc) he]
  exact torus_cube_rational_divergence_all N M (angles t c) hN hM

/-- Integration of the pullback of an algebraic density on the normalized parameter box. -/
def integralLinear (B : S) (hB : Regular B) : OpenRing B →ₗ[K] ℂ where
  toFun a := ∫ x in domain d, value B a x * jac t c x
  map_add' a b := by
    calc
      _ = ∫ x in domain d, (value B a x * jac t c x + value B b x * jac t c x) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        dsimp only
        rw [value_eq _ _ _ (hB x hx), map_add, value_eq _ _ _ (hB x hx),
          value_eq _ _ _ (hB x hx), add_mul]
      _ = _ := integral_add (integrable_density B hB a) (integrable_density B hB b)
  map_smul' k a := by
    calc
      _ = ∫ x in domain d, algebraMap K ℂ k * (value B a x * jac t c x) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        dsimp only
        rw [value_eq _ _ _ (hB x hx), value_eq _ _ _ (hB x hx), atPoint_smul, Algebra.smul_def, mul_assoc]
      _ = _ := by rw [integral_const_mul, RingHom.id_apply, Algebra.smul_def]

/-- The complex period of the relative algebraic class; exact forms
integrate to zero by Stokes on the actual torus–cube chain. -/
def periodLinear (B : S) (hB : Regular B) : OpenTop B →ₗ[K] ℂ :=
  (exactForms (coordinate B) (fiberDerivative (polarPolynomial B))).liftQ (integralLinear B hB) (by
    intro a ha
    have hc : topClass (coordinate B) (fiberDerivative (polarPolynomial B)) a = 0 :=
      Submodule.Quotient.mk_eq_zero _ |>.mpr ha
    obtain ⟨g,hg,he⟩ := (topClass_eq_zero_iff _ _ a).mp hc
    rw [LinearMap.mem_ker, ← he]
    exact integral_exact B hB g hg)

@[simp] theorem periodLinear_class (B : S) (hB : Regular B) (a : OpenRing B) :
    periodLinear B hB (topClass (coordinate B) (fiberDerivative (polarPolynomial B)) a) =
      ∫ x in domain d, value B a x * jac t c x := rfl

/-- The normalized period divides out one full turn for each angular coordinate. -/
def normalizedPeriod (B : S) (hB : Regular B) : OpenTop B →ₗ[K] ℂ :=
  (turnRate^t)⁻¹ • periodLinear B hB

/-- On a rational kernel with logarithmic torus volume, the normalized period
is the usual box integral of its numerator divided by its denominator. -/
theorem normalizedPeriod_rationalTopClass (N B : S) (hB : Regular B) :
    normalizedPeriod B hB (rationalTopClass N B) =
      ∫ x in domain d, polynomialValue x N / polynomialValue x B := by
  change (turnRate^t)⁻¹ * (periodLinear B hB (rationalTopClass N B)) = _
  rw [rationalTopClass, periodLinear_class]
  have hrate : turnRate ≠ 0 := by simp [turnRate, Real.pi_ne_zero]
  have he := setIntegral_congr_fun (μ := volume) (show MeasurableSet (domain d) from measurableSet_Icc)
    (fun x hx => value_rationalDensity_mul_jac N B x (hB x hx))
  rw [he, integral_const_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hrate), one_mul]

end
end BinomialPowerSums.RelativeTopDeRham.FixedFiber
