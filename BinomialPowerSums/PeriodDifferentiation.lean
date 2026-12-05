import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import BinomialPowerSums.AlternatingRegularPeriod

open MeasureTheory Filter Set Metric
open scoped Topology

namespace BinomialPowerSums.HarmonicPeriods

private theorem hasDerivAt_integral_compact_chain {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {K : Set X} (hK : IsCompact K) (hfull : ∀ᵐ x ∂μ, x ∈ K)
    {U : Set ℂ} {z₀ : ℂ} (hU : U ∈ 𝓝 z₀)
    (F D : ℂ → X → ℂ)
    (hFm : ∀ z, Measurable (F z)) (hDm : ∀ z, Measurable (D z))
    (hF : ContinuousOn (F z₀) K)
    (hD : ContinuousOn (Function.uncurry D) (U ×ˢ K))
    (hd : ∀ z ∈ U, ∀ x ∈ K, HasDerivAt (fun t ↦ F t x) (D z x) z) :
    HasDerivAt (fun z ↦ ∫ x, F z x ∂μ) (∫ x, D z₀ x ∂μ) z₀ := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF
  obtain ⟨B, hB⟩ := ((isCompact_closedBall z₀ r).prod hK).exists_bound_of_continuousOn
    (hD.mono (Set.prod_mono hsub (fun _ hx ↦ hx)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds z₀ hr)
    (.of_forall fun z ↦ (hFm z).aestronglyMeasurable)
    ((integrable_const C).mono' (hFm z₀).aestronglyMeasurable (hfull.mono fun x hx ↦ hC x hx))
    (hDm z₀).aestronglyMeasurable
    (hfull.mono fun x hx z hz ↦ hB (z,x) ⟨hz,hx⟩)
    (integrable_const B)
    (hfull.mono fun x hx z hz ↦ hd z (hsub hz) x hx)).2

noncomputable section

open TorusSymbol

private abbrev ChainPoint (s : ℕ) (e : (Bool × ℕ) →₀ ℕ) :=
  (Fin s → UnitAddCircle) × ((i : Block e) → Fin (i.1.val.2 + 1) → ℝ)

private theorem continuous_chain_coeff (s : ℕ) (e : (Bool × ℕ) →₀ ℕ)
    (p : SignedCoefficients (Block e)) :
    Continuous (fun x : ChainPoint s e ↦ signedEval (fun i ↦ ∏ k, x.2 i k)
      (torusProduct x.1) (starRingEnd ℂ (torusProduct x.1)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [signedEval] using (continuous_const : Continuous (fun _ : ChainPoint s e ↦ (a : ℂ)))
  | add a b ha hb => simpa using! ha.add hb
  | mul_X p i hp =>
    simp only [map_mul]
    apply hp.mul
    cases i with
    | inl i => simp [signedEval]; fun_prop
    | inr b => cases b <;> simp [signedEval] <;> fun_prop

private theorem continuous_chain_eval (s : ℕ) (e : (Bool × ℕ) →₀ ℕ)
    (p : Polynomial (SignedCoefficients (Block e))) :
    Continuous (fun y : ℂ × ChainPoint s e ↦ evaluateOnChain s e p y.1 y.2) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [evaluateOnChain] using! hp.add hq
  | monomial n c =>
    simpa [evaluateOnChain] using!
      ((continuous_chain_coeff s e c).comp continuous_snd).mul (continuous_fst.pow n)

/-- At a fixed parameter, a block polynomial is continuous in the chain variables. -/
theorem continuous_evaluateOnChain (s : ℕ) (e : (Bool × ℕ) →₀ ℕ)
    (p : Polynomial (SignedCoefficients (Block e))) (z : ℂ) :
    Continuous (evaluateOnChain s e p z) := by
  have hpair : Continuous (fun x : ChainPoint s e ↦ (z, x)) :=
    (continuous_const : Continuous (fun _ : ChainPoint s e ↦ z)).prodMk continuous_id
  simpa only [Function.comp_def] using! (continuous_chain_eval s e p).comp hpair

private theorem hasDerivAt_chain_eval (s : ℕ) (e : (Bool × ℕ) →₀ ℕ)
    (p : Polynomial (SignedCoefficients (Block e))) (z : ℂ) (x : ChainPoint s e) :
    HasDerivAt (fun t ↦ evaluateOnChain s e p t x) (evaluateOnChain s e p.derivative z x) z := by
  let φ := signedEval (fun i : Block e ↦ ∏ k, x.2 i k)
    (torusProduct x.1) (starRingEnd ℂ (torusProduct x.1))
  simpa only [evaluateOnChain, Polynomial.eval₂_eq_eval_map, Polynomial.derivative_map, φ]
    using (p.map φ).hasDerivAt z

/-- Nonvanishing on the compact chain persists for nearby parameters. -/
theorem regular_block_neighborhood (s : ℕ) (e : (Bool × ℕ) →₀ ℕ)
    (B : Polynomial (SignedCoefficients (Block e))) {z₀ : ℂ}
    (hregular : ∀ x, (∀ i k, x.2 i k ∈ Icc (0 : ℝ) 1) → evaluateOnChain s e B z₀ x ≠ 0) :
    ∀ᶠ z in 𝓝 z₀, ∀ x, (∀ i k, x.2 i k ∈ Icc (0 : ℝ) 1) → evaluateOnChain s e B z x ≠ 0 := by
  let K : Set (ChainPoint s e) := univ ×ˢ univ.pi (fun i : Block e ↦ cube (i.1.val.2 + 1))
  have hK : IsCompact K := isCompact_univ.prod (isCompact_univ_pi fun _ ↦
    isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have coords (x : ChainPoint s e) (hx : x ∈ K) (i : Block e) (k : Fin (i.1.val.2 + 1)) :
      x.2 i k ∈ Icc (0 : ℝ) 1 := hx.2 i (mem_univ _) k (mem_univ _)
  have jointly (p : Polynomial (SignedCoefficients (Block e))) := continuous_chain_eval s e p
  let V : Set (ℂ × ChainPoint s e) := {y | evaluateOnChain s e B y.1 y.2 ≠ 0}
  have hV : IsOpen V := isOpen_ne_fun (jointly B) continuous_const
  have hfiber : ({z₀} : Set ℂ) ×ˢ K ⊆ V := by
    rintro ⟨z,x⟩ ⟨hz,hx⟩
    obtain rfl : z = z₀ := hz
    exact hregular x (coords x hx)
  obtain ⟨U,W,hU,_,hz,hW,hUW⟩ := generalized_tube_lemma isCompact_singleton hK hV hfiber
  filter_upwards [hU.mem_nhds (hz (mem_singleton z₀))] with z hzu x hx
  exact @hUW (z,x) ⟨hzu, hW ⟨mem_univ _, fun i _ k _ ↦ hx i k⟩⟩

set_option maxHeartbeats 1000000 in
/-- A rational function with no pole on the integration chain is integrable. -/
theorem integrable_rational_block (s : ℕ) (e : (Bool × ℕ) →₀ ℕ)
    (A B : Polynomial (SignedCoefficients (Block e))) {z : ℂ}
    (hregular : ∀ x, (∀ i k, x.2 i k ∈ Icc (0 : ℝ) 1) → evaluateOnChain s e B z x ≠ 0) :
    Integrable (fun x ↦ evaluateOnChain s e A z x / evaluateOnChain s e B z x)
      ((torusHaar (Fin s)).prod (blockMeasure e)) := by
  let K : Set (ChainPoint s e) := univ ×ˢ univ.pi (fun i : Block e ↦ cube (i.1.val.2 + 1))
  have hK : IsCompact K := isCompact_univ.prod (isCompact_univ_pi fun _ ↦
    isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hc (p : Polynomial (SignedCoefficients (Block e))) := continuous_evaluateOnChain s e p z
  have hcon := (hc A).continuousOn.div ((hc B).continuousOn (s := K)) (fun x hx ↦
    hregular x (fun i k ↦ hx.2 i (mem_univ _) k (mem_univ _)))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hcon
  apply (integrable_const C).mono' ((hc A).measurable.div (hc B).measurable).aestronglyMeasurable
  have hproj := Measure.quasiMeasurePreserving_snd (μ := torusHaar (Fin s)) (ν := blockMeasure e)
  filter_upwards [hproj.tendsto_ae.eventually (ae_block_interior e)] with x hx
  exact hC x ⟨mem_univ _, fun i _ k _ ↦ Ioo_subset_Icc_self (hx i k)⟩

/-- Differentiate the rational torus–cube integral with respect to its
parameter. Nonvanishing of the denominator on the single compact fiber
at the given parameter suffices. Numerators and denominators are the
polynomials used in the original-variable period representation. -/
theorem hasDerivAt_rational_block_integral (s : ℕ) (e : (Bool × ℕ) →₀ ℕ)
    (A B : Polynomial (SignedCoefficients (Block e))) {z₀ : ℂ}
    (hregular : ∀ x, (∀ i k, x.2 i k ∈ Icc (0 : ℝ) 1) → evaluateOnChain s e B z₀ x ≠ 0) :
    HasDerivAt
      (fun z ↦ ∫ x, evaluateOnChain s e A z x / evaluateOnChain s e B z x
        ∂(torusHaar (Fin s)).prod (blockMeasure e))
      (∫ x, evaluateOnChain s e (A.derivative * B - A * B.derivative) z₀ x /
        evaluateOnChain s e (B ^ 2) z₀ x ∂(torusHaar (Fin s)).prod (blockMeasure e)) z₀ := by
  let K : Set (ChainPoint s e) := univ ×ˢ univ.pi (fun i : Block e ↦ cube (i.1.val.2 + 1))
  have hK : IsCompact K := isCompact_univ.prod (isCompact_univ_pi fun _ ↦
    isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have coords (x : ChainPoint s e) (hx : x ∈ K) (i : Block e) (k : Fin (i.1.val.2 + 1)) :
      x.2 i k ∈ Icc (0 : ℝ) 1 := hx.2 i (mem_univ _) k (mem_univ _)
  let U := {z : ℂ | ∀ x, (∀ i k, x.2 i k ∈ Icc (0 : ℝ) 1) → evaluateOnChain s e B z x ≠ 0}
  have hU : U ∈ 𝓝 z₀ := regular_block_neighborhood s e B hregular
  have hn (z : ℂ) (hz : z ∈ U) (x : ChainPoint s e) (hx : x ∈ K) :
      evaluateOnChain s e B z x ≠ 0 := hz x (coords x hx)
  have jointly (p : Polynomial (SignedCoefficients (Block e))) := continuous_chain_eval s e p
  have hfull : ∀ᵐ x ∂(torusHaar (Fin s)).prod (blockMeasure e), x ∈ K := by
    have hproj := Measure.quasiMeasurePreserving_snd (μ := torusHaar (Fin s)) (ν := blockMeasure e)
    filter_upwards [hproj.tendsto_ae.eventually (ae_block_interior e)] with x hx
    exact ⟨mem_univ _, fun i _ k _ ↦ Ioo_subset_Icc_self (hx i k)⟩
  let C := A.derivative * B - A * B.derivative
  let D := B ^ 2
  have hden (y : ℂ × ChainPoint s e) (hy : y ∈ U ×ˢ K) :
      evaluateOnChain s e D y.1 y.2 ≠ 0 := by
    simpa only [D, evaluateOnChain, Polynomial.eval₂_pow] using pow_ne_zero 2 (hn y.1 hy.1 y.2 hy.2)
  have atParam (p : Polynomial (SignedCoefficients (Block e))) (z : ℂ) :=
    continuous_evaluateOnChain s e p z
  apply hasDerivAt_integral_compact_chain (X := ChainPoint s e)
    (μ := (torusHaar (Fin s)).prod (blockMeasure e)) (K := K) (U := U) (z₀ := z₀)
    hK hfull hU
    (fun z x ↦ evaluateOnChain s e A z x / evaluateOnChain s e B z x)
    (fun z x ↦ evaluateOnChain s e C z x / evaluateOnChain s e D z x)
  · exact fun z ↦ (atParam A z).measurable.div (atParam B z).measurable
  · exact fun z ↦ (atParam C z).measurable.div (atParam D z).measurable
  · exact (atParam A z₀).continuousOn.div (atParam B z₀).continuousOn
      (fun x hx ↦ hregular x (coords x hx))
  · exact (jointly C).continuousOn.div (jointly D).continuousOn hden
  · intro z hz x hx
    simpa only [C, D, evaluateOnChain, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow] using!
      (hasDerivAt_chain_eval s e A z x).div (hasDerivAt_chain_eval s e B z x) (hn z hz x hx)

/-- Numerator after differentiating A/B n times with denominator B^(n+1). -/
def blockDerivativeNumerator {R : Type*} [CommRing R] (A B : Polynomial R) : ℕ → Polynomial R
  | 0 => A
  | n+1 =>
    let Q := blockDerivativeNumerator A B n
    Q.derivative * B - Polynomial.C (n + 1 : R) * Q * B.derivative

private theorem normalize_quotient_power (a da b db : ℂ) (n : ℕ) :
    (da * b^(n+1) - a * (((n : ℂ)+1) * b^n * db)) / (b^(n+1))^2 =
      (da * b - ((n : ℂ)+1)*a*db)/b^(n+2) := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp [hb, pow_succ]
    ring

/-- The rational integrands in the iterated formula are consecutive actual
parameter derivatives on every point of the chain where the denominator is nonzero. -/
theorem hasDerivAt_blockDerivativeRatio (s : ℕ) (e : (Bool × ℕ) →₀ ℕ)
    (A B : Polynomial (SignedCoefficients (Block e))) (n : ℕ) (x : ChainPoint s e) {z : ℂ}
    (hregular : evaluateOnChain s e B z x ≠ 0) :
    HasDerivAt (fun t ↦ evaluateOnChain s e (blockDerivativeNumerator A B n) t x /
      evaluateOnChain s e (B^(n+1)) t x)
      (evaluateOnChain s e (blockDerivativeNumerator A B (n+1)) z x /
        evaluateOnChain s e (B^(n+2)) z x) z := by
  let Q := blockDerivativeNumerator A B n
  have hd := (hasDerivAt_chain_eval s e Q z x).div
    ((hasDerivAt_chain_eval s e B z x).pow (n+1)) (pow_ne_zero (n+1) hregular)
  simp only [Pi.pow_apply, Nat.cast_add, Nat.cast_one, Nat.add_one_sub_one] at hd
  simp only [blockDerivativeNumerator, evaluateOnChain, Polynomial.eval₂_sub,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_natCast,
    Polynomial.eval₂_one, map_add, map_natCast, map_one]
  convert! hd using 1
  exact (normalize_quotient_power _ _ _ _ _).symm

/-- On each regular parameter fiber, every iterated complex derivative is
an integral on the same closed chain. In order n the denominator is B^(n+1). -/
theorem iteratedDeriv_rational_block_integral (s : ℕ) (e : (Bool × ℕ) →₀ ℕ)
    (A B : Polynomial (SignedCoefficients (Block e))) (n : ℕ) {z₀ : ℂ}
    (hregular : ∀ x, (∀ i k, x.2 i k ∈ Icc (0 : ℝ) 1) → evaluateOnChain s e B z₀ x ≠ 0) :
    iteratedDeriv n (fun z ↦ ∫ x, evaluateOnChain s e A z x / evaluateOnChain s e B z x
      ∂(torusHaar (Fin s)).prod (blockMeasure e)) z₀ =
      ∫ x, evaluateOnChain s e (blockDerivativeNumerator A B n) z₀ x /
        evaluateOnChain s e (B^(n+1)) z₀ x ∂(torusHaar (Fin s)).prod (blockMeasure e) := by
  induction n generalizing z₀ with
  | zero => simp [blockDerivativeNumerator]
  | succ n ih =>
    let Q := blockDerivativeNumerator A B n
    have hb (x : ChainPoint s e) (hx : ∀ i k, x.2 i k ∈ Icc (0 : ℝ) 1) :
        evaluateOnChain s e (B^(n+1)) z₀ x ≠ 0 := by
      simpa only [evaluateOnChain, Polynomial.eval₂_pow] using pow_ne_zero (n+1) (hregular x hx)
    have h := hasDerivAt_rational_block_integral s e Q (B^(n+1)) hb
    have he : iteratedDeriv n (fun z ↦ ∫ x, evaluateOnChain s e A z x / evaluateOnChain s e B z x
        ∂(torusHaar (Fin s)).prod (blockMeasure e)) =ᶠ[𝓝 z₀]
        (fun z ↦ ∫ x, evaluateOnChain s e Q z x / evaluateOnChain s e (B^(n+1)) z x
          ∂(torusHaar (Fin s)).prod (blockMeasure e)) :=
      (regular_block_neighborhood s e B hregular).mono fun z hz ↦ ih hz
    rw [iteratedDeriv_succ, he.deriv_eq, h.deriv]
    apply integral_congr_ae
    filter_upwards with x
    simp only [blockDerivativeNumerator, Q, evaluateOnChain, Polynomial.derivative_pow_succ,
      Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_natCast, Polynomial.eval₂_one,
      map_add, map_natCast, map_one]
    apply normalize_quotient_power

/-- The polynomial pair representing the signed period block gives a
differentiable function of the original variable at every point of the
disk given by the period construction. -/
theorem alternating_regular_block_differentiable (e : (Bool × ℕ) →₀ ℕ) :
    ∃ A B : Polynomial (SignedCoefficients (Block e)), ∀ (s : ℕ) (w : ℂ),
      (2 : ℝ) ^ (s+1) * ‖w‖ < 1 →
      let I := fun z : ℂ ↦ ∫ x, evaluateOnChain s e A z x / evaluateOnChain s e B z x
          ∂(torusHaar (Fin s)).prod (blockMeasure e)
      I (-(w^2)) = (rationalBlockPeriod s e (-w) w + rationalBlockPeriod s e w (-w))/2 ∧
        DifferentiableAt ℂ I (-(w^2)) := by
  obtain ⟨A,B,h⟩ := alternating_regular_block e
  refine ⟨A,B,fun s w hw ↦ ?_⟩
  obtain ⟨hB,hI⟩ := h s w hw
  exact ⟨hI,(hasDerivAt_rational_block_integral s e A B hB).differentiableAt⟩

end
end BinomialPowerSums.HarmonicPeriods
