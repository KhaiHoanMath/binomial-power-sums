import BinomialPowerSums.RelativePeriodPairing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring

/-! # The integral of a rational coordinate divergence

Each circular coordinate is parametrized by exp(2πit); each remaining
coordinate follows the unit interval. The cofactor which multiplies the i-th
primitive omits the i-th coordinate speed.
-/

namespace BinomialPowerSums.HarmonicPeriods.RelativeBox

open MvPolynomial MeasureTheory Set
open scoped ContDiff BigOperators

noncomputable section

variable {d : ℕ}

abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℂ

/-- Substitution of separately parametrized coordinates. -/
def chartValue (φ : Fin d → ℝ → ℂ) (x : BoxParameter d) : Fin d → ℂ :=
  fun i ↦ φ i (x i)

/-- Smoothness of a polynomial in separately parametrized coordinates. -/
theorem contDiff_eval_chart (φ : Fin d → ℝ → ℂ) (hs : ∀ i, ContDiff ℝ ∞ (φ i))
    (p : Poly d) : ContDiff ℝ ∞ (fun x ↦ eval (chartValue φ x) p) := by
  induction p using MvPolynomial.induction_on with
  | C z => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p j hp =>
    simpa! only [map_mul, eval_X, chartValue, Function.comp_apply] using hp.mul ((hs j).comp (contDiff_apply ℝ ℝ j))

/-- The coordinate derivative of a polynomial after varying a single input. -/
theorem hasDerivAt_eval_update (u : Fin d → ℂ) (i : Fin d) (z : ℝ → ℂ) {s : ℝ} {v : ℂ}
    (hz : HasDerivAt z v s) (p : Poly d) :
    HasDerivAt (fun t ↦ eval (Function.update u i (z t)) p)
      (eval (Function.update u i (z s)) (pderiv i p) * v) s := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [pderiv_C, map_zero, eval_C, zero_mul] using hasDerivAt_const s c
  | add p q hp hq =>
    simpa only [map_add, add_mul] using hp.fun_add hq
  | mul_X p j hp =>
    rw [pderiv_mul]
    simp only [map_add, map_mul, eval_X]
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self, pderiv_X_self, map_one, mul_one, add_mul, mul_assoc,
        mul_comm v (z s)] using hp.fun_mul hz
    · simp only [Function.update_of_ne hj, pderiv_X_of_ne hj, map_zero, mul_zero, add_zero]
      simpa! only [mul_assoc, mul_comm v (u j)] using hp.mul_const (u j)

private theorem chart_update (φ : Fin d → ℝ → ℂ) (x : BoxParameter d) (i : Fin d) (t : ℝ) :
    chartValue φ (Function.update x i t) = Function.update (chartValue φ x) i (φ i t) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [chartValue]
  · simp [chartValue, Function.update_of_ne hj]

def cofactor (v : Fin d → ℝ → ℂ) (i : Fin d) (x : BoxParameter d) : ℂ :=
  ∏ j ∈ Finset.univ.erase i, v j (x j)

private theorem cofactor_update (v : Fin d → ℝ → ℂ) (x : BoxParameter d) (i : Fin d) (t : ℝ) :
    cofactor v i (Function.update x i t) = cofactor v i x := by
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The evaluated quotient-rule numerator divided by the square of the
denominator. The derivative here is in the indicated complex coordinate. -/
def rationalPartial (P Q : Poly d) (i : Fin d) (u : Fin d → ℂ) : ℂ :=
  (eval u (pderiv i P) * eval u Q - eval u P * eval u (pderiv i Q)) / (eval u Q)^2

def primitiveCoefficient (P Q : Poly d) (φ v : Fin d → ℝ → ℂ) (i : Fin d)
    (x : BoxParameter d) : ℂ :=
  (eval (chartValue φ x) P / eval (chartValue φ x) Q) * cofactor v i x

private theorem primitive_smooth (P Q : Poly d) (φ v : Fin d → ℝ → ℂ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (i : Fin d) (x : BoxParameter d) (hQ : eval (chartValue φ x) Q ≠ 0) :
    ContDiffAt ℝ ∞ (primitiveCoefficient P Q φ v i) x := by
  unfold primitiveCoefficient
  simp only [div_eq_mul_inv]
  apply ((contDiff_eval_chart φ hφ P).contDiffAt.mul ((contDiff_eval_chart φ hφ Q).contDiffAt.inv hQ)).mul
  exact contDiffAt_prod fun j _ ↦ ((hv j).comp (contDiff_apply ℝ ℝ j)).contDiffAt

theorem coordinate_derivative (P Q : Poly d) (φ v : Fin d → ℝ → ℂ)
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (hd : ∀ j t, HasDerivAt (φ j) (v j t) t)
    (i : Fin d) (x : BoxParameter d) (hQ : eval (chartValue φ x) Q ≠ 0) :
    fderiv ℝ (primitiveCoefficient P Q φ v i) x (coordinateFrame i) =
      rationalPartial P Q i (chartValue φ x) * ∏ j, v j (x j) := by
  let u := chartValue φ x
  have hupdate : Function.update u i (φ i (x i)) = u := Function.update_eq_self _ _
  have hp := hasDerivAt_eval_update u i (φ i) (hd i (x i)) P
  have hq := hasDerivAt_eval_update u i (φ i) (hd i (x i)) Q
  have hn : eval (Function.update u i (φ i (x i))) Q ≠ 0 := hupdate.symm ▸ hQ
  have h := (hp.fun_div hq hn).mul_const (cofactor v i x)
  rw [hupdate] at h
  let f := primitiveCoefficient P Q φ v i
  have hfun : (fun t ↦ (eval (Function.update u i (φ i t)) P /
      eval (Function.update u i (φ i t)) Q) * cofactor v i x) =
      f ∘ Function.update x i := by
    funext t
    simp only [Function.comp_apply, f, primitiveCoefficient, chart_update, cofactor_update, u]
  rw [hfun] at h
  have hx := (primitive_smooth P Q φ v hφ hv i x hQ).differentiableAt (by simp)
  have hx' : DifferentiableAt ℝ f (Function.update x i (x i)) := by
    simpa only [Function.update_eq_self] using hx
  have hbetween := hx'.hasFDerivAt.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))
  rw [Function.update_eq_self] at hbetween
  have he := hbetween.unique h
  change fderiv ℝ f x (Pi.single i 1) = _
  rw [he, ← Finset.mul_prod_erase Finset.univ (fun j ↦ v j (x j)) (Finset.mem_univ i)]
  dsimp [rationalPartial, cofactor, u]
  ring

private theorem eval_zero_face (P : Poly d) (i : Fin d)
    (hP : X i ∣ P) (u : Fin d → ℂ) (hu : u i = 0) : eval u P = 0 := by
  rcases hP with ⟨p,rfl⟩
  simp [hu]

private theorem eval_one_face (P : Poly d) (i : Fin d)
    (hP : 1-X i ∣ P) (u : Fin d → ℂ) (hu : u i = 1) : eval u P = 0 := by
  rcases hP with ⟨p,rfl⟩
  simp [hu]

private theorem cofactor_faces {n : ℕ} (v : Fin (n+1) → ℝ → ℂ) (i : Fin (n+1))
    (x : BoxParameter n) : cofactor v i (i.insertNth 1 x) = cofactor v i (i.insertNth 0 x) := by
  apply Finset.prod_congr rfl
  intro j hj
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)
  simp

private theorem chart_faces {n : ℕ} (φ : Fin (n+1) → ℝ → ℂ) (i : Fin (n+1))
    (x : BoxParameter n) (hi : φ i 1 = φ i 0) :
    chartValue φ (i.insertNth 1 x) = chartValue φ (i.insertNth 0 x) := by
  funext j
  obtain rfl | hji := eq_or_ne j i
  · simpa [chartValue] using hi
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hji
    simp [chartValue]

/-- Integrating an algebraic divergence over a product of closed paths and
intervals gives zero. The analytic hypotheses say that the parametrizations are
smooth and all rational denominators stay nonzero on the closed chain. -/
theorem integral_rational_divergence {n : ℕ} (P Q : Fin (n+1) → Poly (n+1))
    (angular : Finset (Fin (n+1))) (φ v : Fin (n+1) → ℝ → ℂ)
    (hs : ∀ i, ContDiff ℝ ∞ (φ i)) (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (hd : ∀ i t, HasDerivAt (φ i) (v i t) t)
    (ha : ∀ i ∈ angular, φ i 1 = φ i 0)
    (hi : ∀ i ∉ angular, φ i 0 = 0 ∧ φ i 1 = 1)
    (hP : ∀ i ∉ angular, X i ∣ P i ∧ 1-X i ∣ P i)
    (hQ : ∀ i x, x ∈ domain (n+1) → eval (chartValue φ x) (Q i) ≠ 0) :
    (∫ x in domain (n+1), (∑ i, rationalPartial (P i) (Q i) i (chartValue φ x)) *
        ∏ j, v j (x j)) = 0 := by
  let f i := primitiveCoefficient (P i) (Q i) φ v i
  have cf i x (hx : x ∈ domain (n+1)) : ContDiffAt ℝ ∞ (f i) x :=
    primitive_smooth _ _ _ _ hs hv i x (hQ i x hx)
  have hr : EqOn (fun x ↦ (∑ i, rationalPartial (P i) (Q i) i (chartValue φ x)) *
        ∏ j, v j (x j)) (fun x ↦ ∑ i, fderiv ℝ (f i) x (coordinateFrame i)) (domain (n+1)) := by
    intro x hx
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact (coordinate_derivative _ _ _ _ hs hv hd i x (hQ i x hx)).symm
  have ht : ∀ (i : Fin (n+1)) (x : BoxParameter n), f i (i.insertNth 1 x) = f i (i.insertNth 0 x) := by
    intro i x
    dsimp only [f, primitiveCoefficient]
    rw [cofactor_faces]
    by_cases h : i ∈ angular
    · rw [chart_faces φ i x (ha i h)]
    · have hz := eval_zero_face (P i) i (hP i h).1 (chartValue φ (i.insertNth 0 x))
          (by simpa [chartValue] using (hi i h).1)
      have ho := eval_one_face (P i) i (hP i h).2 (chartValue φ (i.insertNth 1 x))
          (by simpa [chartValue] using (hi i h).2)
      simp only [hz,ho,zero_div,zero_mul]
  rw [setIntegral_congr_fun (show MeasurableSet (domain (n+1)) from measurableSet_Icc) hr]
  have e := integral_divergence_of_hasFDerivAt_off_countable' (0 : BoxParameter (n+1)) 1
    (fun _ ↦ zero_le_one) f (fun i x ↦ fderiv ℝ (f i) x) ∅ Set.countable_empty
    (fun i x hx ↦ (cf i x hx).continuousAt.continuousWithinAt) (by
      intro x hx i
      have hx' : x ∈ domain (n+1) := ⟨fun j ↦ (hx.1 j (mem_univ _)).1.le, fun j ↦ (hx.1 j (mem_univ _)).2.le⟩
      exact ((cf i x hx').differentiableAt (by simp)).hasFDerivAt) (by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply continuousOn_finsetSum
      intro i _ x hx
      exact ((cf i x hx).continuousAt_fderiv (by simp)).clm_apply continuousAt_const |>.continuousWithinAt)
  change (∫ x in Icc (0 : BoxParameter (n+1)) 1, ∑ i, fderiv ℝ (f i) x (Pi.single i 1)) = 0
  rw [e]
  apply Finset.sum_eq_zero
  intro i _
  apply sub_eq_zero.mpr (setIntegral_congr_fun measurableSet_Icc ?_)
  exact fun x _ ↦ ht i x

def turnRate : ℂ := 2*(Real.pi : ℂ)*Complex.I

def parameter (angular : Finset (Fin d)) (i : Fin d) (t : ℝ) : ℂ :=
  if i ∈ angular then Complex.exp (turnRate*(t:ℂ)) else t

def speed (angular : Finset (Fin d)) (i : Fin d) (t : ℝ) : ℂ :=
  if i ∈ angular then Complex.exp (turnRate*(t:ℂ))*turnRate else 1

theorem contDiff_parameter (angular : Finset (Fin d)) (i : Fin d) :
    ContDiff ℝ ∞ (parameter angular i) := by
  have hcast : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  change ContDiff ℝ ∞ (fun t : ℝ ↦ if i ∈ angular then Complex.exp (turnRate*(t:ℂ)) else (t:ℂ))
  by_cases h : i ∈ angular <;> simp only [h, if_true, if_false] <;> fun_prop

theorem contDiff_speed (angular : Finset (Fin d)) (i : Fin d) :
    ContDiff ℝ ∞ (speed angular i) := by
  have hcast : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  change ContDiff ℝ ∞ (fun t : ℝ ↦ if i ∈ angular then Complex.exp (turnRate*(t:ℂ))*turnRate else 1)
  by_cases h : i ∈ angular <;> simp only [h, if_true, if_false] <;> fun_prop

/-- The rational coordinate divergence pairs to zero on the normalized product
of unit circles and intervals. -/
theorem torus_cube_rational_divergence {n : ℕ} (P Q : Fin (n+1) → Poly (n+1))
    (angular : Finset (Fin (n+1)))
    (hP : ∀ i ∉ angular, X i ∣ P i ∧ 1-X i ∣ P i)
    (hQ : ∀ i x, x ∈ domain (n+1) → eval (chartValue (parameter angular) x) (Q i) ≠ 0) :
    (∫ x in domain (n+1),
      (∑ i, rationalPartial (P i) (Q i) i (chartValue (parameter angular) x)) *
        ∏ j, speed angular j (x j)) = 0 := by
  apply integral_rational_divergence P Q angular _ _ (contDiff_parameter angular)
    (contDiff_speed angular) _ _ _ hP hQ
  · intro i t
    have hid := (hasDerivAt_id t).ofReal_comp
    change HasDerivAt (fun t : ℝ ↦ if i ∈ angular then Complex.exp (turnRate*(t:ℂ)) else (t:ℂ)) _ t
    by_cases hi : i ∈ angular
    · simpa [speed,hi] using (hid.const_mul turnRate).cexp
    · simpa [speed,hi] using hid
  · intro i hi
    simp [parameter, hi, turnRate, Complex.exp_two_pi_mul_I]
  · intro i hi
    simp [parameter,hi]

/-- The rational divergence identity also covers the zero-dimensional chain. -/
theorem torus_cube_rational_divergence_all (P Q : Fin d → Poly d)
    (angular : Finset (Fin d))
    (hP : ∀ i ∉ angular, X i ∣ P i ∧ 1-X i ∣ P i)
    (hQ : ∀ i x, x ∈ domain d → eval (chartValue (parameter angular) x) (Q i) ≠ 0) :
    (∫ x in domain d,
      (∑ i, rationalPartial (P i) (Q i) i (chartValue (parameter angular) x)) *
        ∏ j, speed angular j (x j)) = 0 := by
  cases d with
  | zero => simp
  | succ n => exact torus_cube_rational_divergence P Q angular hP hQ

end
end BinomialPowerSums.HarmonicPeriods.RelativeBox
