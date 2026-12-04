import BinomialPowerSums.PeriodCancellation
import BinomialPowerSums.HarmonicBlockIntegral
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Polynomial numerator and denominator regular on the closed cube

The two outer indeterminates scale the torus factors. The coefficient ring
is a rational polynomial ring in the block parameters. Every divided
difference is canceled there, before specializing the cube coordinates.
-/

namespace BinomialPowerSums.HarmonicPeriods

open MvPolynomial PeriodCancellation Finset Set MeasureTheory

noncomputable section

abbrev PeriodPolynomial (κ : Type*) := MvPolynomial Bool (MvPolynomial κ ℚ)

/-- Numerator and denominator after cancellation in the polynomial ring. -/
def regularPair {κ : Type*} : List (Bool × κ) → PeriodPolynomial κ × PeriodPolynomial κ
  | [] => (1,1-(X false+X true))
  | (b,k)::steps =>
      let (p,q) := regularPair steps
      (Classical.choose (cross_dvd b (X k) p q), q * dilate b (X k) q)

/-- Evaluate the scalar parameters of the cubes and the two torus-scaled variables. -/
def evaluate {κ : Type*} (v : κ → ℝ) (A B : ℂ) : PeriodPolynomial κ →+* ℂ :=
  eval₂Hom (eval₂Hom (Rat.castHom ℂ) (fun i ↦ (v i:ℂ))) (fun b ↦ if b then B else A)

private theorem evaluate_dilate {κ : Type*} (v : κ → ℝ) (A B : ℂ) (b : Bool) (k : κ)
    (p : PeriodPolynomial κ) :
    evaluate v A B (dilate b (X k) p) =
      evaluate v (if b then A else (v k:ℂ)*A) (if b then (v k:ℂ)*B else B) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evaluate]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, map_mul]
    apply congrArg (fun z : ℂ ↦ _ * z)
    cases b <;> cases j <;> simp [dilate_X,evaluate]

private theorem scaled_norm {A B : ℂ} (h : ‖A‖+‖B‖<1) (b : Bool)
    {v : ℝ} (hv0 : 0≤v) (hv1 : v≤1) :
    ‖if b then A else (v:ℂ)*A‖ + ‖if b then (v:ℂ)*B else B‖ < 1 := by
  have hh : ‖(v:ℂ)‖ ≤ 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hv0] using hv1
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true, norm_mul]
  · exact lt_of_le_of_lt (add_le_add (mul_le_of_le_one_left (norm_nonneg A) hh) le_rfl) h
  · exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg B) hh)) h

/-- All denominator factors are nonzero even on the boundary of the box. -/
theorem regularPair_den_ne_zero {κ : Type*} (steps : List (Bool × κ)) (v : κ → ℝ)
    (A B : ℂ) (h : ‖A‖+‖B‖<1) (hv : ∀ i, v i ∈ Set.Icc 0 1) :
    evaluate v A B (regularPair steps).2 ≠ 0 := by
  induction steps generalizing A B with
  | nil =>
    have hh := (norm_add_le A B).trans_lt h
    change evaluate v A B (1-(X false+X true)) ≠ 0
    simp only [evaluate, map_sub, map_one, map_add, eval₂Hom_X', Bool.false_eq_true,
      if_false, if_true, sub_ne_zero]
    exact fun he ↦ by rw [← he, norm_one] at hh; exact lt_irrefl _ hh
  | cons s steps ih =>
    obtain ⟨b,k⟩ := s
    change evaluate v A B ((regularPair steps).2 * dilate b (X k) (regularPair steps).2) ≠ 0
    rw [map_mul, evaluate_dilate]
    exact mul_ne_zero (ih _ _ h) (ih _ _ (scaled_norm h b (hv k).1 (hv k).2))

/-- On the interior the literal divided differences have the regularized
rational expression as their value. -/
theorem dividedGeometric_eq_regularPair {κ : Type*} (steps : List (Bool × κ)) (v : κ → ℝ)
    (A B : ℂ) (h : ‖A‖+‖B‖<1) (hv : ∀ i, v i ∈ Set.Ioo 0 1) :
    dividedGeometric (steps.map fun s ↦ (s.1,v s.2)) A B =
      evaluate v A B (regularPair steps).1 / evaluate v A B (regularPair steps).2 := by
  induction steps generalizing A B with
  | nil => simp [dividedGeometric,regularPair,evaluate]
  | cons s steps ih =>
    obtain ⟨b,k⟩ := s
    let P := (regularPair steps).1
    let Q := (regularPair steps).2
    let A' := if b then A else (v k:ℂ)*A
    let B' := if b then (v k:ℂ)*B else B
    have hs : ‖A'‖+‖B'‖<1 := scaled_norm h b (hv k).1.le (hv k).2.le
    have hc (i) : v i ∈ Set.Icc 0 1 := ⟨(hv i).1.le,(hv i).2.le⟩
    have hQ := regularPair_den_ne_zero steps v A B h hc
    have hQ' := regularPair_den_ne_zero steps v A' B' hs hc
    have hz : (1:ℂ)-(v k:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (hv k).2.ne')
    let N := Classical.choose (cross_dvd b (X k) P Q)
    have hN : P*dilate b (X k) Q - dilate b (X k) P*Q = C (1 - X k)*N :=
      Classical.choose_spec (cross_dvd b (X k) P Q)
    have hw := congrArg (evaluate v A B) hN
    have hC (a : MvPolynomial κ ℚ) : evaluate v A B (C a) =
        eval₂Hom (Rat.castHom ℂ) (fun i ↦ (v i:ℂ)) a := by simp [evaluate]
    simp only [map_sub,map_mul,evaluate_dilate,hC,map_one,eval₂Hom_X'] at hw
    change evaluate v A B P * evaluate v A' B' Q - evaluate v A' B' P * evaluate v A B Q =
      (1-(v k:ℂ)) * evaluate v A B N at hw
    rw [List.map_cons, dividedGeometric]
    change (dividedGeometric _ A B - dividedGeometric _ A' B') / (1-(v k:ℂ)) = _
    rw [ih A B h, ih A' B' hs]
    change (evaluate v A B P/evaluate v A B Q-evaluate v A' B' P/evaluate v A' B' Q) / (1-(v k:ℂ)) =
      evaluate v A B N /
        evaluate v A B (Q*dilate b (X k) Q)
    rw [map_mul,evaluate_dilate]
    change _ = _/(evaluate v A B Q * evaluate v A' B' Q)
    change evaluate v A B Q ≠ 0 at hQ
    change evaluate v A' B' Q ≠ 0 at hQ'
    field_simp [hQ,hQ',hz]
    linear_combination hw

/-- Block coordinates are indexed once for the common numerator and denominator. -/
def taggedBlocks (e : (Bool × ℕ) →₀ ℕ) : List (Bool × Block e) :=
  (univ : Finset (Block e)).toList.map fun i ↦ (i.1.val.1,i)

/-- Specialization of the polynomial pair at the products of the cube coordinates. -/
def regularBlockKernel (e : (Bool × ℕ) →₀ ℕ) (A B : ℂ)
    (v : (i : Block e) → Fin (i.1.val.2+1) → ℝ) : ℂ :=
  let V := fun i : Block e ↦ ∏ k, v i k
  let pq := regularPair (taggedBlocks e)
  evaluate V A B pq.1 / evaluate V A B pq.2

/-- The regular numerator represents the same function almost everywhere
on the fixed integration chain, where all block coordinates are interior. -/
theorem rationalBlockKernel_eq_regular (e : (Bool × ℕ) →₀ ℕ) (A B : ℂ)
    (v : (i : Block e) → Fin (i.1.val.2+1) → ℝ) (h : ‖A‖+‖B‖ < 1)
    (hv : ∀ i k, v i k ∈ Set.Ioo 0 1) :
    rationalBlockKernel e A B v = regularBlockKernel e A B v := by
  let V := fun i : Block e ↦ ∏ k, v i k
  have hV (i : Block e) : V i ∈ Set.Ioo 0 1 := by
    refine ⟨prod_pos (fun k _ ↦ (hv i k).1),?_⟩
    have hp := Finset.prod_lt_prod_of_nonempty (s := (univ : Finset (Fin (i.1.val.2+1))))
      (g := fun _ ↦ (1:ℝ)) (fun k _ ↦ (hv i k).1) (fun k _ ↦ (hv i k).2) univ_nonempty
    simpa only [V,prod_const_one] using hp
  convert dividedGeometric_eq_regularPair (taggedBlocks e) V A B h hV using 1
  · simp only [rationalBlockKernel,blockSteps,taggedBlocks,List.map_map, Function.comp_def,V]
  · rfl

/-- The actual denominator polynomial stays nonzero at every point of the
closed integration cubes in the geometric convergence disc. -/
theorem regularBlockKernel_den_ne_zero (e : (Bool × ℕ) →₀ ℕ) (A B : ℂ)
    (v : (i : Block e) → Fin (i.1.val.2+1) → ℝ) (h : ‖A‖+‖B‖ < 1)
    (hv : ∀ i k, v i k ∈ Set.Icc 0 1) :
    evaluate (fun i ↦ ∏ k, v i k) A B (regularPair (taggedBlocks e)).2 ≠ 0 := by
  apply regularPair_den_ne_zero _ _ _ _ h
  intro i
  refine ⟨prod_nonneg (fun k _ ↦ (hv i k).1),?_⟩
  simpa using Finset.prod_le_prod (s := (univ : Finset (Fin (i.1.val.2+1))))
    (fun k _ ↦ (hv i k).1) (fun k _ ↦ (hv i k).2)

/-- The rational period equality with the denominator that is nonzero
on the entire compact chain. -/
theorem hasSum_integral_regularBlock (s : ℕ) (e : (Bool × ℕ) →₀ ℕ) (x y : ℂ)
    (h : (2:ℝ)^s*(‖x‖+‖y‖)<1) :
    HasSum (fun n : ℕ ↦ ∑ k ∈ range (n+1), (n.choose k:ℂ)*x^(n-k)*y^k*mixedIntegral s e (n-k) k)
      (∫ z, regularBlockKernel e (x*TorusSymbol.torusProduct z.1)
        (y*starRingEnd ℂ (TorusSymbol.torusProduct z.1)) z.2
        ∂(TorusSymbol.torusHaar (Fin s)).prod (blockMeasure e)) := by
  convert hasSum_integral_rationalBlock s e x y h using 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
    (ae_block_interior e)] with z hz
  exact (rationalBlockKernel_eq_regular e _ _ _ ((norm_torus_arguments_le _ _ _ _).trans_lt h) hz).symm

/-- Absolute Bochner integrability of the regular quotient on the fixed chain. -/
theorem integrable_regularBlock (s : ℕ) (e : (Bool × ℕ) →₀ ℕ) (x y : ℂ)
    (h : (2:ℝ)^s*(‖x‖+‖y‖)<1) :
    Integrable (fun z ↦ regularBlockKernel e (x*TorusSymbol.torusProduct z.1)
      (y*starRingEnd ℂ (TorusSymbol.torusProduct z.1)) z.2)
      ((TorusSymbol.torusHaar (Fin s)).prod (blockMeasure e)) := by
  let μ := (TorusSymbol.torusHaar (Fin s)).prod (blockMeasure e)
  let F (n : ℕ) (z : (Fin s → UnitAddCircle) × ((i : Block e) → Fin (i.1.val.2+1) → ℝ)) :=
    shell e n (x*TorusSymbol.torusProduct z.1) (y*starRingEnd ℂ (TorusSymbol.torusProduct z.1)) z.2
  let R := (2:ℝ)^s*(‖x‖+‖y‖)
  let G (n : ℕ) := (n:ℝ)^(Fintype.card (Block e))*R^n
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hs : Summable G := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (Fintype.card (Block e))
    (r := R) (by simpa only [Real.norm_of_nonneg hR] using h)
  have hv : ∀ᵐ z ∂μ, ∀ i k, z.2 i k ∈ Set.Ioo 0 1 :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (ae_block_interior e)
  have hsum : Integrable (fun z ↦ ∑' n, F n z) μ := by
    apply Integrable.of_bound (Measurable.tsum (fun n ↦
      (show Continuous (F n) by dsimp [F,shell]; fun_prop).measurable)).aestronglyMeasurable (∑' n, G n)
    filter_upwards [hv] with z hz
    have hb (n) : ‖F n z‖ ≤ G n := by
      apply (norm_shell_le e n _ _ hz).trans
      dsimp [G,R]
      gcongr
      exact norm_torus_arguments_le s x y z.1
    have hf := Summable.of_nonneg_of_le (fun n ↦ norm_nonneg (F n z)) hb hs
    exact (norm_tsum_le_tsum_norm hf).trans (hf.tsum_le_tsum hb hs)
  apply hsum.congr
  filter_upwards [hv] with z hz
  have hn := (norm_torus_arguments_le s x y z.1).trans_lt h
  exact (shell_tsum_eq_rational e _ _ _ hn hz).trans (rationalBlockKernel_eq_regular e _ _ _ hn hz)

end
end BinomialPowerSums.HarmonicPeriods
