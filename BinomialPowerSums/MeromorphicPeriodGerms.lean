import BinomialPowerSums.PeriodRepresentativeJets
import Mathlib.Analysis.Meromorphic.Basic

/-! # The connection on meromorphic period germs

Differentiation on punctured germs is independent of the value assigned at a
pole. On meromorphic germs it is additive and satisfies Leibniz, including for
rational coefficients whose denominator vanishes at the center.
-/

namespace BinomialPowerSums.HarmonicPeriods
open Filter RelativePeriodAlgebra PeriodSubquotient
open scoped Topology
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter

noncomputable section

/-- The germ of the ordinary complex derivative. -/
def puncturedDerivative (z₀ : ℂ) (v : Germ (𝓝[≠] z₀) ℂ) : Germ (𝓝[≠] z₀) ℂ :=
  v.liftOn (fun f ↦ Germ.ofFun (deriv f)) fun _ _ h ↦ h.nhdsNE_deriv.germ_eq

@[simp] theorem puncturedDerivative_ofFun (z₀ : ℂ) (f : ℂ → ℂ) :
    puncturedDerivative z₀ (Germ.ofFun f) = Germ.ofFun (deriv f) := rfl

theorem rationalParameterValue_meromorphicAt (z₀ : ℂ) (a : RatFunc ℚ) :
    MeromorphicAt (fun z ↦ rationalParameterValue z a) z₀ := by
  have hp (p : Polynomial ℚ) :
      AnalyticAt ℂ (fun z : ℂ ↦ p.eval₂ (algebraMap ℚ ℂ) z) z₀ := by
    change AnalyticAt ℂ (fun z : ℂ ↦ Polynomial.aeval z p) z₀
    apply Differentiable.analyticAt
    exact fun z ↦ (p.hasDerivAt_aeval z).differentiableAt
  exact (hp a.num).meromorphicAt.div (hp a.denom).meromorphicAt

/-- The actual meromorphic germs form a subspace over the rational function field. -/
def meromorphicGerms (z₀ : ℂ) : Submodule (RatFunc ℚ) (Germ (𝓝[≠] z₀) ℂ) where
  carrier := {v | ∃ f : ℂ → ℂ, MeromorphicAt f z₀ ∧ Germ.ofFun f = v}
  zero_mem' := ⟨0, analyticAt_const.meromorphicAt, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g, hf.add hg, rfl⟩
  smul_mem' := by
    rintro a _ ⟨f,hf,rfl⟩
    exact ⟨_, (rationalParameterValue_meromorphicAt z₀ a).mul hf, rfl⟩

/-- Multiplication of any two meromorphic germs obeys the ordinary product rule. -/
theorem puncturedDerivative_mul_meromorphic {z₀ : ℂ} {v w : Germ (𝓝[≠] z₀) ℂ}
    (hv : v ∈ meromorphicGerms z₀) (hw : w ∈ meromorphicGerms z₀) :
    puncturedDerivative z₀ (v*w) =
      puncturedDerivative z₀ v * w + v * puncturedDerivative z₀ w := by
  obtain ⟨f, hf, rfl⟩ := hv
  obtain ⟨g, hg, rfl⟩ := hw
  apply Germ.coe_eq.mpr
  filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z h k
  exact deriv_fun_mul h.differentiableAt k.differentiableAt

/-- Germ evaluation of rational coefficients intertwines both derivations. -/
theorem puncturedDerivative_rationalCoefficientGerm (z₀ : ℂ) (a : RatFunc ℚ) :
    puncturedDerivative z₀ (rationalCoefficientGerm z₀ a) =
      rationalCoefficientGerm z₀ (rationalParameter.deriv a) :=
  Germ.coe_eq.mpr ((eventually_hasDerivAt_rationalParameter z₀ a).mono fun _ h ↦ h.deriv)

/-- The connection on actual meromorphic germs at an arbitrary complex parameter. -/
def meromorphicGermConnection (z₀ : ℂ) : Connection (RatFunc ℚ) (meromorphicGerms z₀) where
  deriv :=
    { toFun := fun v ↦ ⟨puncturedDerivative z₀ v, by
        obtain ⟨f, hf, hv⟩ := v.property
        exact ⟨deriv f, hf.deriv, (congrArg (puncturedDerivative z₀) hv)⟩⟩
      map_zero' := Subtype.ext (Germ.coe_eq.mpr (.of_forall (fun z ↦ deriv_const z (0:ℂ))))
      map_add' := by
        rintro ⟨_,f,hf,rfl⟩ ⟨_,g,hg,rfl⟩
        apply Subtype.ext
        apply Germ.coe_eq.mpr
        filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z h k
        exact deriv_fun_add h.differentiableAt k.differentiableAt }
  leibniz a v := by
    apply Subtype.ext
    change puncturedDerivative z₀ (rationalCoefficientGerm z₀ a * v.1) =
      rationalCoefficientGerm z₀ (rationalParameter.deriv a) * v.1 +
        rationalCoefficientGerm z₀ a * puncturedDerivative z₀ v.1
    rw [← puncturedDerivative_rationalCoefficientGerm]
    exact puncturedDerivative_mul_meromorphic ⟨_, rationalParameterValue_meromorphicAt z₀ a, rfl⟩ v.2

@[simp] theorem meromorphicGermConnection_deriv_val (z₀ : ℂ) (v : meromorphicGerms z₀) :
    ((meromorphicGermConnection z₀).deriv v).1 = puncturedDerivative z₀ v.1 := rfl

/-- On the open disk in a period representation every jet of the generating
function is holomorphic, including at algebraic parameters. -/
theorem HasOriginalVariablePeriodsOn.analyticAt_representativeJet {q s : ℕ} {b : Fin q → ℚ}
    {u : ℕ → ℚ} {growth : ℝ} (H : HasOriginalVariablePeriodsOn s b u growth)
    (n : ℕ) {z₀ : ℂ} (hz₀ : growth * ‖z₀‖ < 1) :
    AnalyticAt ℂ (iteratedDeriv n (representativeSeries u)) z₀ := by
  obtain ⟨P,A,B,p,_,h⟩ := H.representative_jets
  let U := {z : ℂ | growth * ‖z‖ < 1}
  have hopen : IsOpen U := isOpen_lt (continuous_const.mul continuous_norm) continuous_const
  apply DifferentiableOn.analyticAt (s := U) _ (hopen.mem_nhds hz₀)
  intro z hz
  have heq : iteratedDeriv n (representativeSeries u) =ᶠ[𝓝 z]
      representativeBlockJet s b P A B p n :=
    (show ∀ᶠ w in 𝓝 z, w ∈ U from hopen.mem_nhds hz).mono fun w hw ↦ (h w hw).2 n
  have hd := (hasDerivAt_representativeBlockJet b P A B p n (h z hz).1).differentiableAt
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

/-- Every rational differential operator applied to the period defines an
actual meromorphic germ at every center in its disk of convergence. -/
theorem HasOriginalVariablePeriodsOn.representativeJetMap_range_le_meromorphicGerms
    {q s : ℕ} {b : Fin q → ℚ} {u : ℕ → ℚ} {growth : ℝ}
    (H : HasOriginalVariablePeriodsOn s b u growth) {z₀ : ℂ} (hz₀ : growth * ‖z₀‖ < 1) :
    (representativeJetMap u z₀).range ≤ meromorphicGerms z₀ := by
  rintro _ ⟨a,rfl⟩
  rw [representativeJetMap, jetMap_apply]
  refine ⟨_, MeromorphicAt.fun_sum fun n _ ↦ ?_, rfl⟩
  exact (rationalParameterValue_meromorphicAt z₀ (a n)).mul
    (H.analyticAt_representativeJet n hz₀).meromorphicAt

end
end BinomialPowerSums.HarmonicPeriods
