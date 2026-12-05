import BinomialPowerSums.RelativePeriodConnection
import Mathlib.Algebra.AlgebraicCard

/-! # Testing period-germ relations on transcendental fibers

A transcendental complex parameter gives an embedding of ℚ(z) into ℂ. Such
parameters are dense, so continuity of a rational differential combination
on the punctured regular disk lets fixed-fiber vanishing imply germ vanishing. -/

namespace BinomialPowerSums.HarmonicPeriods

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

/-- Specialization of the entire function field at a transcendental parameter. -/
def transcendentalParameterEmbedding (z : ℂ) (hz : Transcendental ℚ z) : RatFunc ℚ →+* ℂ :=
  RatFunc.liftRingHom (Polynomial.aeval z).toRingHom
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (transcendental_iff_injective.mp hz))

@[simp] theorem transcendentalParameterEmbedding_apply (z : ℂ) (hz : Transcendental ℚ z) (c : RatFunc ℚ) :
    transcendentalParameterEmbedding z hz c = rationalParameterValue z c := by
  rw [transcendentalParameterEmbedding, RatFunc.liftRingHom_apply]
  rfl

/-- A rational differential relation on all nearby transcendental fibers
vanishes as an equality of punctured complex germs. -/
theorem periodJetMap_eq_zero_of_transcendental_fibers (s : ℕ) {e : (Bool × ℕ) →₀ ℕ}
    (A B : BlockPolynomial e) (a : ℕ →₀ RatFunc ℚ) {z₀ : ℂ}
    (hreg : ∀ x, OnBlockChain x → evaluateOnChain s e B z₀ x ≠ 0)
    (hz : ∀ᶠ z in 𝓝[≠] z₀, ∀ h : Transcendental ℚ z,
      ∑ n ∈ a.support, transcendentalParameterEmbedding z h (a n) *
        iteratedDeriv n (blockIntegral s A B) z = 0) :
    periodJetMap s A B z₀ a = 0 := by
  let F (z : ℂ) := ∑ n ∈ a.support,
    rationalParameterValue z (a n) * iteratedDeriv n (blockIntegral s A B) z
  have den : Dense {z : ℂ | Transcendental ℚ z} :=
    (volume : Measure ℂ).dense_of_ae ((Algebraic.countable ℚ ℂ).ae_notMem volume)
  have hz' : ∀ᶠ z in 𝓝[≠] z₀, Transcendental ℚ z → F z = 0 := by
    filter_upwards [hz] with z h ht
    simpa only [transcendentalParameterEmbedding_apply, F] using h ht
  rw [periodJetMap_apply]
  apply Germ.coe_eq.mpr
  filter_upwards [rationalBlock_horizontal_evaluation s A B a hreg,
    eventually_eventually_nhdsWithin.mpr hz', self_mem_nhdsWithin] with z hd hne hzc
  rw [isOpen_compl_singleton.nhdsWithin_eq hzc] at hne
  have hfreq := (mem_closure_iff_frequently.mp (den z)).and_eventually hne
  exact tendsto_nhds_unique_of_frequently_eq hd.continuousAt tendsto_const_nhds
    (hfreq.mono fun t ht ↦ ht.2 ht.1)

open PeriodSubquotient RelativePeriodAlgebra
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter

section Cyclic
variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
    (D : Connection (RatFunc ℚ) V) (v : V)

/-- Evaluate rational differential operators on the given class of a differential module. -/
def classJetMap : (ℕ →₀ RatFunc ℚ) →ₗ[RatFunc ℚ] V :=
  Finsupp.linearCombination _ fun n ↦ (D.deriv^[n]) v

theorem classJetMap_range : (classJetMap D v).range = D.cyclic v :=
  Finsupp.range_linearCombination _

theorem classJetMap_deriv (a : ℕ →₀ RatFunc ℚ) :
    D.deriv (classJetMap D v a) = classJetMap D v (operatorConnection.deriv a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single n c =>
    simp only [classJetMap,Finsupp.linearCombination_single,D.leibniz,operatorConnection,
      Finsupp.liftAddHom_apply_single,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,
      Finsupp.singleAddHom_apply,map_add,Function.iterate_succ_apply']
    rfl

/-- It suffices to compute the fixed-fiber evaluations of the differentiated
class at transcendental parameters. Their target scalars are specialized by the
actual embedding at that fiber. -/
theorem classJetMap_ker_le_of_fixed_fibers (s : ℕ) {e : (Bool × ℕ) →₀ ℕ}
    (A B : BlockPolynomial e) {z₀ : ℂ}
    (hreg : ∀ x, OnBlockChain x → evaluateOnChain s e B z₀ x ≠ 0)
    (hfiber : ∀ᶠ z in 𝓝[≠] z₀, ∀ ht : Transcendental ℚ z, ∃ L : V →+ ℂ,
      (∀ c x, L (c • x) = transcendentalParameterEmbedding z ht c * L x) ∧
      ∀ n, L ((D.deriv^[n]) v) = ∫ x, blockJet s A B n z x
        ∂(TorusSymbol.torusHaar (Fin s)).prod (blockMeasure e)) :
    LinearMap.ker (classJetMap D v) ≤ LinearMap.ker (periodJetMap s A B z₀) := by
  intro a ha
  apply periodJetMap_eq_zero_of_transcendental_fibers s A B a hreg
  filter_upwards [hfiber, (regular_block_neighborhood s e B hreg).filter_mono nhdsWithin_le_nhds] with z hf hr
  intro ht
  obtain ⟨L,hL,hv⟩ := hf ht
  have hF : L (classJetMap D v a) = 0 := by rw [show classJetMap D v a = 0 from ha, map_zero]
  simp only [classJetMap,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,hL,hv] at hF
  have hJ (n : ℕ) : iteratedDeriv n (blockIntegral s A B) z =
      ∫ x, blockJet s A B n z x ∂(TorusSymbol.torusHaar (Fin s)).prod (blockMeasure e) :=
    iteratedDeriv_rational_block_integral s e A B n hr
  simpa only [hJ] using hF

/-- The image of differential operators on a germ is a horizontal quotient of the
cyclic source module, with the parameter derivative determined on operator representatives. -/
def HasCyclicJetQuotient {W : Type*} [AddCommGroup W] [Module (RatFunc ℚ) W]
    (J : (ℕ →₀ RatFunc ℚ) →ₗ[RatFunc ℚ] W) : Prop :=
    ∃ (E : Connection (RatFunc ℚ) J.range) (L : D.cyclic v →ₗ[RatFunc ℚ] J.range),
      Function.Surjective L ∧
      (∀ a, L ⟨classJetMap D v a, classJetMap_range D v ▸ ⟨a,rfl⟩⟩ = J.rangeRestrict a) ∧
      (∀ x, L ((D.restrictCyclic v).deriv x) = E.deriv (L x)) ∧
      E.cyclic (J.rangeRestrict (Finsupp.single 0 1)) = ⊤

/-- A compatible operator evaluation descends from a cyclic class to its image. -/
theorem cyclic_quotient_of_class_relations {W : Type*} [AddCommGroup W] [Module (RatFunc ℚ) W]
    (J : (ℕ →₀ RatFunc ℚ) →ₗ[RatFunc ℚ] W)
    (hstab : ∀ a ∈ LinearMap.ker J, operatorConnection.deriv a ∈ LinearMap.ker J)
    (hker : LinearMap.ker (classJetMap D v) ≤ LinearMap.ker J) :
    HasCyclicJetQuotient D v J := by
  let F := classJetMap D v
  let f := F.codRestrict (D.cyclic v) (fun a ↦ classJetMap_range D v ▸ ⟨a,rfl⟩)
  have hsur : Function.Surjective f := by
    rintro ⟨x,hx⟩
    rw [← classJetMap_range] at hx
    obtain ⟨a,rfl⟩ := hx
    exact ⟨a,rfl⟩
  let q := f.quotKerEquivOfSurjective hsur
  have hk : LinearMap.ker f ≤ LinearMap.ker J.rangeRestrict := by
    intro a ha
    apply Subtype.ext
    exact hker (show F a = 0 from congrArg Subtype.val (show f a = 0 from ha))
  let L := ((LinearMap.ker f).liftQ J.rangeRestrict hk).comp q.symm.toLinearMap
  have hL (a) : L (f a) = J.rangeRestrict a := by
    change ((LinearMap.ker f).liftQ J.rangeRestrict hk) (q.symm (q (Submodule.Quotient.mk a))) = _
    rw [q.symm_apply_apply, Submodule.liftQ_apply]
  obtain ⟨E,hE⟩ := connection_on_range operatorConnection J hstab
  have hcyc := cyclic_jet_range J E hE
  refine ⟨E,L,?_,hL,?_,hcyc⟩
  · intro x
    obtain ⟨a,rfl⟩ := J.surjective_rangeRestrict x
    exact ⟨f a,hL a⟩
  · intro x
    obtain ⟨a,rfl⟩ := hsur x
    have h : (D.restrictCyclic v).deriv (f a) = f (operatorConnection.deriv a) :=
      Subtype.ext (classJetMap_deriv D v a)
    rw [h,hL,hL,hE]

/-- The cyclic module of a class surjects horizontally onto the actual analytic
period module as soon as its rational differential relations vanish on the germ. -/
theorem cyclic_period_of_class_relations (s : ℕ) {e : (Bool × ℕ) →₀ ℕ}
    (A B : BlockPolynomial e) {z₀ : ℂ}
    (hreg : ∀ x, OnBlockChain x → evaluateOnChain s e B z₀ x ≠ 0)
    (hker : LinearMap.ker (classJetMap D v) ≤ LinearMap.ker (periodJetMap s A B z₀)) :
    let J := periodJetMap s A B z₀
    ∃ (E : Connection (RatFunc ℚ) J.range) (L : D.cyclic v →ₗ[RatFunc ℚ] J.range),
      Function.Surjective L ∧
      (∀ a, L ⟨classJetMap D v a, classJetMap_range D v ▸ ⟨a,rfl⟩⟩ = J.rangeRestrict a) ∧
      (∀ x, L ((D.restrictCyclic v).deriv x) = E.deriv (L x)) ∧
      E.cyclic (J.rangeRestrict (Finsupp.single 0 1)) = ⊤ := by
  obtain ⟨_,E,_,_,_,hE,_,_,_,_⟩ := rationalBlock_horizontal_surjection s A B hreg
  apply cyclic_quotient_of_class_relations D v (periodJetMap s A B z₀) _ hker
  intro a ha
  have h : (periodJetMap s A B z₀).rangeRestrict a = 0 := Subtype.ext ha
  have he := hE a
  rw [h, map_zero] at he
  exact congrArg Subtype.val he.symm

end Cyclic

end
end BinomialPowerSums.HarmonicPeriods
