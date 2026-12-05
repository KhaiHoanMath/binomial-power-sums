import BinomialPowerSums.PeriodDifferentiation
import BinomialPowerSums.RationalParameterDerivative
import BinomialPowerSums.PeriodSubquotient
import BinomialPowerSums.OriginalVariablePeriods
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Horizontal evaluation of rational torus–cube integrals

A finite rational differential operator acts on a block integrand by taking its
successive parameter derivatives. Its integral is the same operator applied to
the period. On punctured germs, integration therefore induces a surjective
horizontal map between the two differential spans over ℚ(z). -/

open MeasureTheory Set Filter
open scoped Topology

namespace BinomialPowerSums.HarmonicPeriods
noncomputable section

/-- Evaluation of a rational function of the period parameter. -/
abbrev rationalParameterValue (z : ℂ) (c : RatFunc ℚ) := RatFunc.eval (algebraMap ℚ ℂ) z c

private theorem eventually_regular_coefficient (z₀ : ℂ) (p : Polynomial ℚ) (hp : p ≠ 0) :
    ∀ᶠ z in 𝓝[≠] z₀, p.eval₂ (algebraMap ℚ ℂ) z ≠ 0 := by
  let q := p.map (algebraMap ℚ ℂ)
  have hq : q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr hp
  have h := (Polynomial.finite_setOfPred_isRoot hq).eventually_cofinite_notMem.filter_mono
    (nhdsNE_le_cofinite z₀)
  simpa only [q, mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_map] using h

/-- A rational function acts on punctured germs even when it has a pole at the center. -/
def rationalCoefficientGerm (z₀ : ℂ) : RatFunc ℚ →+* Germ (𝓝[≠] z₀) ℂ where
  toFun a := Germ.ofFun (fun z ↦ rationalParameterValue z a)
  map_one' := Germ.coe_eq.mpr (.of_forall fun _ ↦ RatFunc.eval_one _ _)
  map_zero' := Germ.coe_eq.mpr (.of_forall fun _ ↦ RatFunc.eval_zero _ _)
  map_add' a b := Germ.coe_eq.mpr <| by
    filter_upwards [eventually_regular_coefficient z₀ _ a.denom_ne_zero,
      eventually_regular_coefficient z₀ _ b.denom_ne_zero] with z ha hb
    exact RatFunc.eval_add _ _ ha hb
  map_mul' a b := Germ.coe_eq.mpr <| by
    filter_upwards [eventually_regular_coefficient z₀ _ a.denom_ne_zero,
      eventually_regular_coefficient z₀ _ b.denom_ne_zero] with z ha hb
    exact RatFunc.eval_mul _ _ ha hb

/-- Germs with pointwise multiplication by rational functions of the parameter. -/
instance rationalGermModule (z₀ : ℂ) (T : Type*) [AddCommGroup T] [Module ℂ T] :
    Module (RatFunc ℚ) (Germ (𝓝[≠] z₀) T) :=
  Module.compHom _ (rationalCoefficientGerm z₀)

/-- The differential operators on a family of coefficient germs. -/
def jetMap {T : Type*} [AddCommGroup T] [Module ℂ T] (z₀ : ℂ) (v : ℕ → ℂ → T) :
    (ℕ →₀ RatFunc ℚ) →ₗ[RatFunc ℚ] Germ (𝓝[≠] z₀) T :=
  Finsupp.linearCombination _ (fun n ↦ Germ.ofFun (v n))

theorem jetMap_apply {T : Type*} [AddCommGroup T] [Module ℂ T] (z₀ : ℂ)
    (v : ℕ → ℂ → T) (a : ℕ →₀ RatFunc ℚ) :
    jetMap z₀ v a = Germ.ofFun (fun z ↦ ∑ n ∈ a.support, rationalParameterValue z (a n) • v n z) := by
  rw [jetMap, Finsupp.linearCombination_apply, Finsupp.sum]
  let h := Germ.coeAddHom (M := T) (𝓝[≠] z₀)
  let f (n : ℕ) (z : ℂ) := rationalParameterValue z (a n) • v n z
  change ∑ n ∈ a.support, h (f n) = h (fun z ↦ ∑ n ∈ a.support, f n z)
  rw [← map_sum]
  apply congrArg h
  ext z
  simp only [Finset.sum_apply]

open TorusSymbol

abbrev RationalBlockPoint (s : ℕ) (e : (Bool × ℕ) →₀ ℕ) :=
  (Fin s → UnitAddCircle) × ((i : Block e) → Fin (i.1.val.2 + 1) → ℝ)

def OnBlockChain {s : ℕ} {e : (Bool × ℕ) →₀ ℕ} (x : RationalBlockPoint s e) : Prop :=
  ∀ i k, x.2 i k ∈ Icc (0 : ℝ) 1

abbrev BlockPolynomial (e : (Bool × ℕ) →₀ ℕ) := Polynomial (SignedCoefficients (Block e))

def blockIntegral (s : ℕ) {e : (Bool × ℕ) →₀ ℕ} (A B : BlockPolynomial e) (z : ℂ) : ℂ :=
  ∫ x, evaluateOnChain s e A z x / evaluateOnChain s e B z x
    ∂(torusHaar (Fin s)).prod (blockMeasure e)

def blockJet (s : ℕ) {e : (Bool × ℕ) →₀ ℕ} (A B : BlockPolynomial e)
    (n : ℕ) (z : ℂ) (x : RationalBlockPoint s e) : ℂ :=
  evaluateOnChain s e (blockDerivativeNumerator A B n) z x /
    evaluateOnChain s e (B^(n+1)) z x

/-- Differential operators represented by finite lists of rational coefficients act
on the actual block integral by integrating their actions on its integrand. -/
theorem rationalOperator_blockIntegral (s : ℕ) {e : (Bool × ℕ) →₀ ℕ} (A B : BlockPolynomial e)
    (a : ℕ →₀ RatFunc ℚ) {z : ℂ}
    (hreg : ∀ x, OnBlockChain x → evaluateOnChain s e B z x ≠ 0) :
    ∑ n ∈ a.support, rationalParameterValue z (a n) * iteratedDeriv n (blockIntegral s A B) z =
      ∫ x, ∑ n ∈ a.support, rationalParameterValue z (a n) * blockJet s A B n z x
        ∂(torusHaar (Fin s)).prod (blockMeasure e) := by
  have hi (n : ℕ) : Integrable (blockJet s A B n z) ((torusHaar (Fin s)).prod (blockMeasure e)) :=
    integrable_rational_block s e _ _ (fun x hx ↦ by
      simpa only [evaluateOnChain, Polynomial.eval₂_pow] using pow_ne_zero (n+1) (hreg x hx))
  rw [integral_finsetSum _ (fun n _ ↦ (hi n).const_mul _)]
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_const_mul]
  exact congrArg _ (iteratedDeriv_rational_block_integral s e A B n hreg)

/-- Actual rational integrand germs on the full chain. -/
def integrandJetMap (s : ℕ) {e : (Bool × ℕ) →₀ ℕ} (A B : BlockPolynomial e) (z₀ : ℂ) :
    (ℕ →₀ RatFunc ℚ) →ₗ[RatFunc ℚ]
      Germ (𝓝[≠] z₀) ({x : RationalBlockPoint s e // OnBlockChain x} → ℂ) :=
  jetMap z₀ (fun n z x ↦ blockJet s A B n z x)

/-- Germs of rational differential operators applied to the actual period. -/
def periodJetMap (s : ℕ) {e : (Bool × ℕ) →₀ ℕ} (A B : BlockPolynomial e) (z₀ : ℂ) :
    (ℕ →₀ RatFunc ℚ) →ₗ[RatFunc ℚ] Germ (𝓝[≠] z₀) ℂ :=
  jetMap z₀ (fun n ↦ iteratedDeriv n (blockIntegral s A B))

/-- The evaluation map is represented by the rational differential operator
applied to the ordinary derivatives of the block period. -/
theorem periodJetMap_apply (s : ℕ) {e : (Bool × ℕ) →₀ ℕ} (A B : BlockPolynomial e)
    (z₀ : ℂ) (a : ℕ →₀ RatFunc ℚ) :
    periodJetMap s A B z₀ a = Germ.ofFun (fun z ↦ ∑ n ∈ a.support,
      rationalParameterValue z (a n) * iteratedDeriv n (blockIntegral s A B) z) :=
  jetMap_apply z₀ _ a

/-- Every rational-coefficient germ relation on the differentiations of the
integrand descends to the corresponding germ relation on the period. -/
theorem integrandJetMap_ker_le_periodJetMap_ker (s : ℕ) {e : (Bool × ℕ) →₀ ℕ}
    (A B : BlockPolynomial e) {z₀ : ℂ}
    (hreg : ∀ x, OnBlockChain x → evaluateOnChain s e B z₀ x ≠ 0) :
    LinearMap.ker (integrandJetMap s A B z₀) ≤ LinearMap.ker (periodJetMap s A B z₀) := by
  intro a ha
  rw [LinearMap.mem_ker, integrandJetMap, jetMap_apply] at ha
  rw [LinearMap.mem_ker, periodJetMap, jetMap_apply]
  apply Germ.coe_eq.mpr
  have hfull : ∀ᵐ x ∂(torusHaar (Fin s)).prod (blockMeasure e), OnBlockChain x := by
    have hproj := Measure.quasiMeasurePreserving_snd (μ := torusHaar (Fin s)) (ν := blockMeasure e)
    filter_upwards [hproj.tendsto_ae.eventually (ae_block_interior e)] with x hx
    exact fun i k ↦ Ioo_subset_Icc_self (hx i k)
  filter_upwards [Germ.coe_eq.mp ha,
    (regular_block_neighborhood s e B hreg).filter_mono nhdsWithin_le_nhds] with z hz hr
  change ∑ n ∈ a.support, rationalParameterValue z (a n) * iteratedDeriv n (blockIntegral s A B) z = 0
  rw [rationalOperator_blockIntegral s A B a hr]
  apply integral_eq_zero_of_ae
  filter_upwards [hfull] with x hx
  exact (by simpa [Finset.sum_apply] using congrFun hz ⟨x,hx⟩)

/-- Integration induces a surjection from the rational differential span of the
actual integrand germs onto the span of all differential operators on the period. -/
theorem rationalBlock_jet_surjection (s : ℕ) {e : (Bool × ℕ) →₀ ℕ}
    (A B : BlockPolynomial e) {z₀ : ℂ}
    (hreg : ∀ x, OnBlockChain x → evaluateOnChain s e B z₀ x ≠ 0) :
    ∃ L : (integrandJetMap s A B z₀).range →ₗ[RatFunc ℚ] (periodJetMap s A B z₀).range,
      Function.Surjective L ∧ ∀ a,
        L ((integrandJetMap s A B z₀).rangeRestrict a) = (periodJetMap s A B z₀).rangeRestrict a := by
  let I := integrandJetMap s A B z₀
  let J := periodJetMap s A B z₀
  let q := I.quotKerEquivRange
  have hk : LinearMap.ker I ≤ LinearMap.ker J.rangeRestrict := by
    intro a ha
    exact Subtype.ext ((integrandJetMap_ker_le_periodJetMap_ker s A B hreg) ha)
  let L := ((LinearMap.ker I).liftQ J.rangeRestrict hk).comp q.symm.toLinearMap
  have hL (a) : L (I.rangeRestrict a) = J.rangeRestrict a := by
    change ((LinearMap.ker I).liftQ J.rangeRestrict hk) (q.symm (q (Submodule.Quotient.mk a))) = _
    rw [q.symm_apply_apply, Submodule.liftQ_apply]
  refine ⟨L,?_,hL⟩
  intro y
  obtain ⟨a,rfl⟩ := J.surjective_rangeRestrict y
  exact ⟨I.rangeRestrict a,hL a⟩

open RelativePeriodAlgebra

/-- The derivative on ℚ(z) is the complex derivative away from finitely many poles. -/
theorem eventually_hasDerivAt_rationalParameter (z₀ : ℂ) (a : RatFunc ℚ) :
    ∀ᶠ z in 𝓝[≠] z₀, HasDerivAt (fun t ↦ rationalParameterValue t a)
      (rationalParameterValue z (rationalParameter.deriv a)) z := by
  let φ : Polynomial ℚ →+* RatFunc ℚ := algebraMap _ _
  let N := a.num.derivative * a.denom - a.num * a.denom.derivative
  have hD : rationalParameter.deriv a * (φ a.denom)^2 = φ N := by
    rw [rationalParameter_num_denom,div_mul_cancel₀ _]
    exact pow_ne_zero _ ((map_ne_zero_iff φ (RatFunc.algebraMap_injective ℚ)).mpr a.denom_ne_zero)
  have hg := congrArg (rationalCoefficientGerm z₀) hD
  simp only [map_mul, map_pow] at hg
  have hp (p : Polynomial ℚ) (z : ℂ) :
      HasDerivAt (fun t ↦ p.eval₂ (algebraMap ℚ ℂ) t)
        (p.derivative.eval₂ (algebraMap ℚ ℂ) z) z := by
    simpa only [Polynomial.eval_map,Polynomial.derivative_map] using
      (p.map (algebraMap ℚ ℂ)).hasDerivAt z
  filter_upwards [Germ.coe_eq.mp hg, eventually_regular_coefficient z₀ _ a.denom_ne_zero] with z hz hb
  change rationalParameterValue z (rationalParameter.deriv a) *
    (rationalParameterValue z (φ a.denom)) ^ 2 = rationalParameterValue z (φ N) at hz
  simp only [φ, rationalParameterValue, RatFunc.eval_algebraMap, Algebra.algebraMap_self,
    RingHom.id_apply, N, Polynomial.eval₂_sub, Polynomial.eval₂_mul] at hz
  rw [← eq_div_iff (pow_ne_zero 2 hb)] at hz
  unfold rationalParameterValue
  rw [hz]
  exact (hp a.num z).div (hp a.denom z) hb

theorem hasDerivAt_periodJet (s : ℕ) {e : (Bool × ℕ) →₀ ℕ} (A B : BlockPolynomial e)
    (n : ℕ) {z : ℂ} (hreg : ∀ x, OnBlockChain x → evaluateOnChain s e B z x ≠ 0) :
    HasDerivAt (iteratedDeriv n (blockIntegral s A B)) (iteratedDeriv (n+1) (blockIntegral s A B) z) z := by
  let Q := blockDerivativeNumerator A B n
  have hd := hasDerivAt_rational_block_integral s e Q (B^(n+1)) (z₀ := z) (fun x hx ↦ by
    simpa only [evaluateOnChain, Polynomial.eval₂_pow] using pow_ne_zero (n+1) (hreg x hx))
  have hEq : (fun t ↦ ∫ x, blockJet s A B n t x ∂(torusHaar (Fin s)).prod (blockMeasure e))
      =ᶠ[𝓝 z] iteratedDeriv n (blockIntegral s A B) :=
    (regular_block_neighborhood s e B hreg).mono fun t ht ↦
      (iteratedDeriv_rational_block_integral s e A B n ht).symm
  rw [iteratedDeriv_succ]
  exact (hd.differentiableAt.congr_of_eventuallyEq hEq.symm).hasDerivAt

/-- Horizontal evaluation on arbitrary rational differential combinations of a block.
At points of a punctured neighborhood, differentiating the analytic representative
of the period amounts to integrating the actual pointwise derivative of the
corresponding rational integrand. -/
theorem rationalBlock_horizontal_evaluation (s : ℕ) {e : (Bool × ℕ) →₀ ℕ}
    (A B : BlockPolynomial e) (a : ℕ →₀ RatFunc ℚ) {z₀ : ℂ}
    (hreg : ∀ x, OnBlockChain x → evaluateOnChain s e B z₀ x ≠ 0) :
    ∀ᶠ z in 𝓝[≠] z₀,
      HasDerivAt (fun t ↦ ∑ n ∈ a.support, rationalParameterValue t (a n) *
        iteratedDeriv n (blockIntegral s A B) t)
        (∫ x, deriv (fun t ↦ ∑ n ∈ a.support, rationalParameterValue t (a n) * blockJet s A B n t x) z
          ∂(torusHaar (Fin s)).prod (blockMeasure e)) z := by
  have hc := (eventually_all_finset a.support).mpr
    (fun n _ ↦ eventually_hasDerivAt_rationalParameter z₀ (a n))
  filter_upwards [hc, (regular_block_neighborhood s e B hreg).filter_mono nhdsWithin_le_nhds] with z h hr
  let c (n) := rationalParameterValue z (a n)
  let d (n) := rationalParameterValue z (rationalParameter.deriv (a n))
  let μ := (torusHaar (Fin s)).prod (blockMeasure e)
  have hi (n : ℕ) : Integrable (blockJet s A B n z) μ :=
    integrable_rational_block s e _ _ (fun x hx ↦ by
      simpa only [evaluateOnChain,Polynomial.eval₂_pow] using pow_ne_zero _ (hr x hx))
  have hs : ∀ᵐ x ∂μ, OnBlockChain x := by
    have hproj := Measure.quasiMeasurePreserving_snd (μ := torusHaar (Fin s)) (ν := blockMeasure e)
    filter_upwards [hproj.tendsto_ae.eventually (ae_block_interior e)] with x hx
    exact fun i k ↦ Ioo_subset_Icc_self (hx i k)
  have hdiff : (fun x ↦ deriv (fun t ↦ ∑ n ∈ a.support,
      rationalParameterValue t (a n) * blockJet s A B n t x) z) =ᵐ[μ]
      fun x ↦ ∑ n ∈ a.support, (d n * blockJet s A B n z x +
        c n * blockJet s A B (n+1) z x) := by
    filter_upwards [hs] with x hx
    exact (HasDerivAt.fun_sum (fun n hn ↦ (h n hn).mul
      (hasDerivAt_blockDerivativeRatio s e A B n x (hr x hx)))).deriv
  rw [integral_congr_ae hdiff, integral_finsetSum (f := fun n x ↦
    d n * blockJet s A B n z x + c n * blockJet s A B (n+1) z x) _ (fun n _ ↦
    ((hi n).const_mul (d n)).add ((hi (n+1)).const_mul (c n)))]
  have J (n : ℕ) : (∫ x, blockJet s A B n z x ∂μ) = iteratedDeriv n (blockIntegral s A B) z :=
    (iteratedDeriv_rational_block_integral s e A B n hr).symm
  simp_rw [integral_add ((hi _).const_mul _) ((hi _).const_mul _), integral_const_mul, J]
  exact HasDerivAt.fun_sum (fun n hn ↦ (h n hn).mul (hasDerivAt_periodJet s A B n hr))

open PeriodSubquotient
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter

/-- Differentiating a differential operator sends c∂ⁿ to c′∂ⁿ + c∂ⁿ⁺¹. -/
def operatorConnection : Connection (RatFunc ℚ) (ℕ →₀ RatFunc ℚ) where
  deriv := Finsupp.liftAddHom fun n ↦
    ((Finsupp.singleAddHom n).comp rationalParameter.deriv.toAddMonoidHom) + Finsupp.singleAddHom (n+1)
  leibniz c a := by
    let D : (ℕ →₀ RatFunc ℚ) →+ (ℕ →₀ RatFunc ℚ) := Finsupp.liftAddHom fun n ↦
      ((Finsupp.singleAddHom n).comp rationalParameter.deriv.toAddMonoidHom) + Finsupp.singleAddHom (n+1)
    change D (c • a) = _ + c • D a
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]; abel
    | single n b =>
      simp only [D, Finsupp.smul_single, Finsupp.liftAddHom_apply_single,
        AddMonoidHom.add_apply, AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply,
        smul_add, smul_eq_mul]
      change Finsupp.single n (rationalParameter.deriv (c*b)) + Finsupp.single (n+1) (c*b) =
        Finsupp.single n (rationalParameter.deriv c*b) + (Finsupp.single n (c*rationalParameter.deriv b) +
        Finsupp.single (n+1) (c*b))
      rw [Derivation.leibniz, Finsupp.single_add]
      simp only [smul_eq_mul, mul_comm b (rationalParameter.deriv c)]
      abel

private theorem jetMap_operatorDerivative {T : Type*} [AddCommGroup T] [Module ℂ T]
    (z₀ : ℂ) (v : ℕ → ℂ → T) (a : ℕ →₀ RatFunc ℚ) :
    jetMap z₀ v (operatorConnection.deriv a) =
      Germ.ofFun (fun z ↦ ∑ n ∈ a.support,
        (rationalParameterValue z (rationalParameter.deriv (a n)) • v n z +
          rationalParameterValue z (a n) • v (n+1) z)) := by
  change jetMap z₀ v ((Finsupp.liftAddHom _) a) = _
  rw [Finsupp.liftAddHom_apply, Finsupp.sum, map_sum]
  simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply,
    map_add, jetMap, Finsupp.linearCombination_single]
  let f (n : ℕ) (z : ℂ) := rationalParameterValue z (rationalParameter.deriv (a n)) • v n z +
    rationalParameterValue z (a n) • v (n+1) z
  let h := Germ.coeAddHom (M := T) (𝓝[≠] z₀)
  change ∑ n ∈ a.support, h (f n) = h (fun z ↦ ∑ n ∈ a.support, f n z)
  rw [← map_sum]
  exact congrArg h (funext fun z ↦ Finset.sum_apply _ _ _)

/-- A germ relation among differentiable jets differentiates to a germ relation. -/
theorem jet_kernel_stable {T X : Type*} [AddCommGroup T] [Module ℂ T]
    (e : X → T →ₗ[ℂ] ℂ) (separates : ∀ t : T, (∀ x, e x t = 0) → t = 0)
    (z₀ : ℂ) (v : ℕ → ℂ → T)
    (hv : ∀ᶠ z in 𝓝[≠] z₀, ∀ n x, HasDerivAt (fun t ↦ e x (v n t)) (e x (v (n+1) z)) z)
    (a : ℕ →₀ RatFunc ℚ) (ha : a ∈ LinearMap.ker (jetMap z₀ v)) :
    operatorConnection.deriv a ∈ LinearMap.ker (jetMap z₀ v) := by
  have hc := (eventually_all_finset a.support).mpr
    (fun n _ ↦ eventually_hasDerivAt_rationalParameter z₀ (a n))
  rw [LinearMap.mem_ker, jetMap_apply] at ha
  rw [LinearMap.mem_ker, jetMap_operatorDerivative]
  apply Germ.coe_eq.mpr
  have h0 := eventually_eventually_nhdsWithin.mpr (Germ.coe_eq.mp ha)
  filter_upwards [hc, hv, h0, self_mem_nhdsWithin] with z hc hd hz hne
  rw [isOpen_compl_singleton.nhdsWithin_eq hne] at hz
  apply separates
  intro x
  have hzero : (fun t ↦ ∑ n ∈ a.support,
      rationalParameterValue t (a n) * e x (v n t)) =ᶠ[𝓝 z] (fun _ ↦ 0) := by
    filter_upwards [hz] with t ht
    have h := congrArg (e x) ht
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using h
  have hD := HasDerivAt.fun_sum (fun n hn ↦ (hc n hn).mul (hd n x))
  have h := hzero.deriv_eq
  have hval := hD.deriv
  simp only [Pi.mul_apply] at hval
  rw [hval, deriv_const] at h
  simpa only [map_sum, map_add, map_smul, smul_eq_mul] using h

/-- A linear image inherits the connection when its kernel is stable. -/
theorem connection_on_range {K V W : Type*} [Field K] [Differential K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (D : Connection K V) (f : V →ₗ[K] W)
    (hs : ∀ a ∈ LinearMap.ker f, D.deriv a ∈ LinearMap.ker f) :
    ∃ E : Connection K f.range, ∀ a, E.deriv (f.rangeRestrict a) = f.rangeRestrict (D.deriv a) := by
  let g : f.range → V := fun x ↦ (f.surjective_rangeRestrict x).choose
  have hg (x) : f.rangeRestrict (g x) = x := (f.surjective_rangeRestrict x).choose_spec
  let d (x) := f.rangeRestrict (D.deriv (g x))
  have hd (a : V) : d (f.rangeRestrict a) = f.rangeRestrict (D.deriv a) := by
    have he : f (g (f.rangeRestrict a)) = f a := congrArg Subtype.val (hg _)
    have h := hs (g (f.rangeRestrict a)-a) (by simp only [LinearMap.mem_ker, map_sub, he, sub_self])
    apply Subtype.ext
    change f (D.deriv (g (f.rangeRestrict a))) = f (D.deriv a)
    simpa only [LinearMap.mem_ker, map_sub, sub_eq_zero] using h
  have hz : d 0 = 0 := by simpa using hd 0
  have ha (x y) : d (x+y) = d x + d y := by
    obtain ⟨a,rfl⟩ := f.surjective_rangeRestrict x
    obtain ⟨b,rfl⟩ := f.surjective_rangeRestrict y
    rw [← map_add, hd, map_add, map_add, hd, hd]
  refine ⟨⟨{toFun := d, map_zero' := hz, map_add' := ha},?_⟩,hd⟩
  intro c x
  obtain ⟨a,rfl⟩ := f.surjective_rangeRestrict x
  change d (c • f.rangeRestrict a) = _ + c • d (f.rangeRestrict a)
  rw [← map_smul, hd, D.leibniz, map_add, map_smul, map_smul, hd]

/-- The order-zero jet generates the image of all differential operators. -/
theorem cyclic_jet_range {T : Type*} [AddCommGroup T] [Module (RatFunc ℚ) T]
    (f : (ℕ →₀ RatFunc ℚ) →ₗ[RatFunc ℚ] T) (D : Connection (RatFunc ℚ) f.range)
    (hd : ∀ a, D.deriv (f.rangeRestrict a) = f.rangeRestrict (operatorConnection.deriv a)) :
    D.cyclic (f.rangeRestrict (Finsupp.single 0 1)) = ⊤ := by
  let u (n : ℕ) := f.rangeRestrict (Finsupp.single n 1)
  have hu (n : ℕ) : D.deriv (u n) = u (n+1) := by
    dsimp only [u]
    rw [hd]
    apply congrArg f.rangeRestrict
    change (Finsupp.liftAddHom _) (Finsupp.single n 1) = _
    simp only [Finsupp.liftAddHom_apply_single, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
      Finsupp.singleAddHom_apply]
    change Finsupp.single n (rationalParameter.deriv 1) + Finsupp.single (n+1) 1 = _
    rw [rationalParameter.deriv.map_one_eq_zero, Finsupp.single_zero, zero_add]
  have hgen (n : ℕ) : u n ∈ D.cyclic (u 0) := by
    induction n with
    | zero => exact Submodule.subset_span ⟨0,rfl⟩
    | succ n ih => rw [← hu]; exact D.cyclic_stable (u 0) ih
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨a,rfl⟩ := f.surjective_rangeRestrict x
  induction a using Finsupp.induction_linear with
  | zero => exact (map_zero f.rangeRestrict).symm ▸ (D.cyclic (u 0)).zero_mem
  | add a b ha hb => rw [map_add]; exact (D.cyclic (u 0)).add_mem ha hb
  | single n c =>
    rw [← Finsupp.smul_single_one n c, map_smul]
    exact (D.cyclic (u 0)).smul_mem c (hgen n)

/-- The two spans carry the parameter connections, and integration is a
surjective horizontal map acting on every operator representative. -/
def HasHorizontalBlockEvaluation (s : ℕ) {e : (Bool × ℕ) →₀ ℕ} (A B : BlockPolynomial e)
    (z₀ : ℂ) : Prop :=
    let I := integrandJetMap s A B z₀
    let J := periodJetMap s A B z₀
    ∃ (D : Connection (RatFunc ℚ) I.range) (E : Connection (RatFunc ℚ) J.range)
      (L : I.range →ₗ[RatFunc ℚ] J.range), Function.Surjective L ∧
      (∀ a, D.deriv (I.rangeRestrict a) = I.rangeRestrict (operatorConnection.deriv a)) ∧
      (∀ a, E.deriv (J.rangeRestrict a) = J.rangeRestrict (operatorConnection.deriv a)) ∧
      (∀ a, L (I.rangeRestrict a) = J.rangeRestrict a) ∧
      D.cyclic (I.rangeRestrict (Finsupp.single 0 1)) = ⊤ ∧
      E.cyclic (J.rangeRestrict (Finsupp.single 0 1)) = ⊤ ∧
      ∀ x, L (D.deriv x) = E.deriv (L x)

/-- Integration of a rational block is a surjective horizontal morphism for
the ordinary derivation of ℚ(z). The two connections act on representatives
by differentiating every coefficient and raising the order of each derivative. -/
theorem rationalBlock_horizontal_surjection (s : ℕ) {e : (Bool × ℕ) →₀ ℕ}
    (A B : BlockPolynomial e) {z₀ : ℂ}
    (hreg : ∀ x, OnBlockChain x → evaluateOnChain s e B z₀ x ≠ 0) :
    HasHorizontalBlockEvaluation s A B z₀ := by
  let I := integrandJetMap s A B z₀
  let J := periodJetMap s A B z₀
  let X := {x : RationalBlockPoint s e // OnBlockChain x}
  have hr := (regular_block_neighborhood s e B hreg).filter_mono
    (nhdsWithin_le_nhds (s := ({z₀} : Set ℂ)ᶜ))
  obtain ⟨D,hD⟩ := connection_on_range operatorConnection I <|
    jet_kernel_stable (fun x : X ↦ LinearMap.proj x)
      (fun t ht ↦ funext ht) z₀ (fun n z x ↦ blockJet s A B n z x)
      (hr.mono fun z hz n x ↦ hasDerivAt_blockDerivativeRatio s e A B n x.1 (hz _ x.2))
  obtain ⟨E,hE⟩ := connection_on_range operatorConnection J <|
    jet_kernel_stable (fun _ : Unit ↦ (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
      (fun _ ht ↦ ht ()) z₀ (fun n ↦ iteratedDeriv n (blockIntegral s A B))
      (hr.mono fun z hz n _ ↦ hasDerivAt_periodJet s A B n hz)
  obtain ⟨L,hL,hLrep⟩ := rationalBlock_jet_surjection s A B hreg
  refine ⟨D,E,L,hL,hD,hE,hLrep,cyclic_jet_range I D hD,cyclic_jet_range J E hE,?_⟩
  intro x
  obtain ⟨a,rfl⟩ := I.surjective_rangeRestrict x
  rw [hD,hLrep,hLrep,hE]

/-- A uniform period representation whose blocks all have their horizontal
evaluations on the specified disk. -/
def HasHorizontalOriginalVariablePeriodsOn {q : ℕ} (s : ℕ) (b : Fin q → ℚ)
    (u : ℕ → ℚ) (growth : ℝ) : Prop :=
    ∃ (P : Fin q → MvPolynomial (Bool × ℕ) ℚ)
      (A B : Fin q → (e : (Bool × ℕ) →₀ ℕ) → BlockPolynomial e) (p : Polynomial ℚ),
      (∀ j, ∀ e ∈ (P j).support, (∑ i : Block e, (i.1.val.2+1)) = 2*j.val) ∧
      ∀ z : ℂ, growth * ‖z‖ < 1 →
        (∀ j, ∀ e ∈ (P j).support, HasHorizontalBlockEvaluation s (A j e) (B j e) z) ∧
        HasSum (fun n : ℕ ↦ (u n : ℂ) * z^n) (Polynomial.aeval z p +
          ∑ j, (b j : ℂ) * ∑ e ∈ (P j).support, (((P j).coeff e : ℚ) : ℂ) *
            blockIntegral s (A j e) (B j e) z)

/-- All blocks of an original-variable representation carry their horizontal
evaluations on the same disk and retain their original cube dimensions. -/
theorem HasOriginalVariablePeriodsOn.horizontal_blocks {q s : ℕ} {b : Fin q → ℚ}
    {u : ℕ → ℚ} {growth : ℝ} (h : HasOriginalVariablePeriodsOn s b u growth) :
    HasHorizontalOriginalVariablePeriodsOn s b u growth := by
  obtain ⟨P,A,B,p,hdim,hp⟩ := h
  refine ⟨P,A,B,p,hdim,fun z hz ↦ ?_⟩
  obtain ⟨hr,hs⟩ := hp z hz
  exact ⟨fun j e he ↦ rationalBlock_horizontal_surjection s (A j e) (B j e) (hr j e he),hs⟩
/-- The alternating specialization in the paper's original variable. -/
theorem HasOriginalVariablePeriods.horizontal_blocks {q s : ℕ} {b : Fin q → ℚ} {u : ℕ → ℚ}
    (h : HasOriginalVariablePeriods s b u) :
    HasHorizontalOriginalVariablePeriodsOn s b u (((2 : ℝ)^(s+1))^2) :=
  HasOriginalVariablePeriodsOn.horizontal_blocks h

end
end BinomialPowerSums.HarmonicPeriods
