import BinomialPowerSums.EvenRationalPeriods
import BinomialPowerSums.RegularPeriodKernel
import BinomialPowerSums.CompanionRationalPeriods

/-! Descent of the actual signed rational period integrand to the generating variable. -/

namespace BinomialPowerSums.HarmonicPeriods

open Finset MeasureTheory
open scoped ComplexConjugate

noncomputable section

/-- The two last indeterminates stand for the torus product and its conjugate.
The remaining indeterminates stand for the products within the cube blocks. -/
abbrev SignedCoefficients (κ : Type*) := MvPolynomial (Sum κ Bool) ℚ

/-- Specialize a regular bivariate period numerator or denominator along `(-wU,wW)`,
with the variables for every cube block and both torus factors still formal. -/
def signedLift {κ : Type*} : PeriodPolynomial κ →+* Polynomial (SignedCoefficients κ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (MvPolynomial.rename Sum.inl).toRingHom)
    (fun b ↦ if b then Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inr true))
      else -Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inr false)))

/-- Evaluation on a torus point and a set of block products. -/
def signedEval {κ : Type*} (v : κ → ℝ) (U W : ℂ) : SignedCoefficients κ →+* ℂ :=
  MvPolynomial.eval₂Hom (Rat.castHom ℂ) (Sum.elim (fun i ↦ (v i:ℂ)) (fun b ↦ if b then W else U))

private theorem eval_coeff {κ : Type*} (v : κ → ℝ) (U W : ℂ) (f : MvPolynomial κ ℚ) :
    signedEval v U W (MvPolynomial.rename Sum.inl f) =
      MvPolynomial.eval₂Hom (Rat.castHom ℂ) (fun i ↦ (v i:ℂ)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [signedEval]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp => simp [signedEval] at hp ⊢; rw [hp]; simp

private theorem eval_signedLift {κ : Type*} (v : κ → ℝ) (U W w : ℂ) (p : PeriodPolynomial κ) :
    Polynomial.eval₂ (signedEval v U W) w (signedLift p) = evaluate v (-w*U) (w*W) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [signedLift, evaluate, eval_coeff]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp =>
    simp only [map_mul,Polynomial.eval₂_mul,hp]
    apply congrArg (fun z : ℂ ↦ _ * z)
    cases j <;> simp [signedLift,signedEval,evaluate]
    ring

/-- One explicit polynomial pair with rational coefficients computes the average of the two
signed specializations of the regular block integral, including on the closed cube. -/
theorem alternating_regular_pair {κ : Type*} (steps : List (Bool × κ)) :
    ∃ A B : Polynomial (SignedCoefficients κ), ∀ (v : κ → ℝ) (U W w : ℂ),
      (∀ i, v i ∈ Set.Icc 0 1) → ‖w*U‖+‖w*W‖<1 →
      let eval := Polynomial.eval₂ (signedEval v U W) (-(w^2))
      let pq := regularPair steps
      eval B ≠ 0 ∧ eval A / eval B =
        ((evaluate v (-w*U) (w*W) pq.1 / evaluate v (-w*U) (w*W) pq.2) +
         (evaluate v (w*U) (-w*W) pq.1 / evaluate v (w*U) (-w*W) pq.2))/2 := by
  let pq := regularPair steps
  obtain ⟨A,B,hA,hB⟩ := EvenRationalPeriods.even_fraction_polynomials (signedLift pq.1) (signedLift pq.2)
  refine ⟨A,B, fun v U W w hv hsmall ↦ ?_⟩
  have hp := congrArg (Polynomial.eval₂ (signedEval v U W) w) hA
  have hq := congrArg (Polynomial.eval₂ (signedEval v U W) w) hB
  simp only [Polynomial.eval₂_comp,Polynomial.eval₂_neg,Polynomial.eval₂_pow,Polynomial.eval₂_X,
    Polynomial.eval₂_add,Polynomial.eval₂_mul,map_ofNat,eval_signedLift, neg_neg] at hp hq
  have htwo : Polynomial.eval₂ (signedEval v U W) w (2 : Polynomial (SignedCoefficients κ)) = 2 := by norm_num
  rw [htwo] at hq
  have h₁ := regularPair_den_ne_zero steps v (-w*U) (w*W) (by simpa only [neg_mul,norm_neg] using hsmall) hv
  have h₂ := regularPair_den_ne_zero steps v (w*U) (-w*W) (by simpa only [neg_mul,norm_neg] using hsmall) hv
  constructor
  · rw [hq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) h₁) h₂
  · rw [hp,hq]
    have frac (a b c d : ℂ) (hb : b≠0) (hd : d≠0) :
        (a*d+c*b)/(2*b*d) = (a/b+c/d)/2 := by field_simp
    exact frac _ _ _ _ h₁ h₂


open TorusSymbol

/-- The two-variable data on a chain enter only through the block products and the
torus product together with its conjugate. -/
def evaluateOnChain (s : ℕ) (e : (Bool × ℕ) →₀ ℕ)
    (p : Polynomial (SignedCoefficients (Block e))) (z : ℂ)
    (x : (Fin s → UnitAddCircle) × ((i : Block e) → Fin (i.1.val.2+1) → ℝ)) : ℂ :=
  Polynomial.eval₂ (signedEval (fun i ↦ ∏ k, x.2 i k) (torusProduct x.1) (starRingEnd ℂ (torusProduct x.1))) z p

/-- A regular block admits one rational expression in the original signed parameter.
Its denominator is nonzero everywhere on the compact chain, and integration gives
the average of the two square-root specializations. -/
theorem alternating_regular_block (e : (Bool × ℕ) →₀ ℕ) :
    ∃ A B : Polynomial (SignedCoefficients (Block e)), ∀ (s : ℕ) (w : ℂ),
      (2:ℝ)^(s+1)*‖w‖<1 →
      (∀ x : (Fin s → UnitAddCircle) × ((i : Block e) → Fin (i.1.val.2+1) → ℝ), (∀ i k, x.2 i k ∈ Set.Icc (0:ℝ) 1) → evaluateOnChain s e B (-(w^2)) x ≠ 0) ∧
      (∫ x, evaluateOnChain s e A (-(w^2)) x / evaluateOnChain s e B (-(w^2)) x
        ∂(torusHaar (Fin s)).prod (blockMeasure e)) =
        (rationalBlockPeriod s e (-w) w + rationalBlockPeriod s e w (-w))/2 := by
  obtain ⟨A,B,hAB⟩ := alternating_regular_pair (taggedBlocks e)
  refine ⟨A,B,fun s w hw ↦ ?_⟩
  have ht : (2:ℝ)^s*(‖w‖+‖w‖)<1 := by rwa [← two_mul,← mul_assoc,← pow_succ]
  let K (a b : ℂ) (x : (Fin s → UnitAddCircle) × ((i : Block e) → Fin (i.1.val.2+1) → ℝ)) :=
    regularBlockKernel e (a*torusProduct x.1) (b*starRingEnd ℂ (torusProduct x.1)) x.2
  have H (x : (Fin s → UnitAddCircle) × ((i : Block e) → Fin (i.1.val.2+1) → ℝ))
      (hx : ∀ i k, x.2 i k ∈ Set.Icc (0:ℝ) 1) :
      evaluateOnChain s e B (-(w^2)) x ≠ 0 ∧
        evaluateOnChain s e A (-(w^2)) x / evaluateOnChain s e B (-(w^2)) x =
          (K (-w) w x + K w (-w) x)/2 := by
    apply hAB (fun i ↦ ∏ k, x.2 i k) (torusProduct x.1) (starRingEnd ℂ (torusProduct x.1)) w
    · intro i
      refine ⟨prod_nonneg (fun k _ ↦ (hx i k).1),?_⟩
      simpa using Finset.prod_le_prod (s := (univ : Finset (Fin (i.1.val.2+1))))
        (fun k _ ↦ (hx i k).1) (fun k _ ↦ (hx i k).2)
    · exact (norm_torus_arguments_le s w w x.1).trans_lt ht
  refine ⟨fun x hx ↦ (H x hx).1, ?_⟩
  let μ := (torusHaar (Fin s)).prod (blockMeasure e)
  have h₁ : Integrable (K (-w) w) μ := integrable_regularBlock _ _ _ _ (by simpa using ht)
  have h₂ : Integrable (K w (-w)) μ := integrable_regularBlock _ _ _ _ (by simpa using ht)
  have he : (fun x ↦ evaluateOnChain s e A (-(w^2)) x / evaluateOnChain s e B (-(w^2)) x) =ᵐ[μ]
      (fun x ↦ (K (-w) w x + K w (-w) x)/2) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (ae_block_interior e)] with x hx
    exact (H x (fun i k ↦ ⟨(hx i k).1.le,(hx i k).2.le⟩)).2
  rw [integral_congr_ae he,integral_div,integral_add h₁ h₂]
  rfl

/-- The ordinary generating series of an alternating companion is a finite rational
linear combination of closed-chain rational periods *in its own generating parameter*.
The cube dimension of each integral is exactly the deformation weight. -/
theorem alternating_original_variable_period (s j : ℕ) :
    ∃ (P : MvPolynomial (Bool×ℕ) ℚ)
      (A B : (e : (Bool×ℕ) →₀ ℕ) → Polynomial (SignedCoefficients (Block e))),
      (∀ e ∈ P.support, (∑ i : Block e, (i.1.val.2+1)) = 2*j) ∧
      ∀ z : ℂ, ((2:ℝ)^(s+1))^2*‖z‖ < 1 →
      (∀ e ∈ P.support, ∀ x : (Fin s → UnitAddCircle) × ((i : Block e) → Fin (i.1.val.2+1) → ℝ),
        (∀ i k, x.2 i k ∈ Set.Icc (0:ℝ) 1) → evaluateOnChain s e (B e) z x ≠ 0) ∧
      HasSum (fun n : ℕ ↦ (Companions.alternatingCompanion (s+1) j n : ℂ)*z^n)
        (∑ e ∈ P.support, ((P.coeff e : ℚ) : ℂ) *
          ∫ x, evaluateOnChain s e (A e) z x / evaluateOnChain s e (B e) z x
            ∂(torusHaar (Fin s)).prod (blockMeasure e)) := by
  classical
  obtain ⟨P,_,hd,H⟩ := companion_rational_periods s j
  choose A B hAB using alternating_regular_block
  refine ⟨P,A,B,hd,fun z hz ↦ ?_⟩
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (-z) (show 0<2 by decide)
  have he : -(w^2) = z := by rw [hw,neg_neg]
  have hn : ‖w‖^2 = ‖z‖ := by rw [← norm_pow,hw,norm_neg]
  have hs : (2:ℝ)^(s+1)*‖w‖<1 := by
    rw [← hn, ← mul_pow] at hz
    nlinarith [sq_nonneg ((2:ℝ)^(s+1)*‖w‖-1)]
  have hpos := (H w hs).2
  have hneg := (H (-w) (by simpa using hs)).2
  simp only [he] at hpos
  simp only [neg_sq, he, neg_neg] at hneg
  refine ⟨fun e _ x hx ↦ he ▸ (hAB e s w hs).1 x hx, ?_⟩
  have hsum := hpos.unique hneg
  convert hpos using 1
  simp_rw [← he, fun e ↦ (hAB e s w hs).2, mul_div_assoc', mul_add]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← hsum]
  ring

end
end BinomialPowerSums.HarmonicPeriods
