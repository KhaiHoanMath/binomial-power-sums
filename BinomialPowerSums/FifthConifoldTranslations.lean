import BinomialPowerSums.FifthConifoldTransport
import BinomialPowerSums.FormalLogTranslations

/-!
# The full conifold translation group in the actual fifth-power solution field

Every complex translation of the conifold logarithm preserves the generated
solution ring. Transport through the proved origin--conifold comparison gives
an additive one-parameter group of actual differential automorphisms. Its
action on every horizontal functional is the identity plus the parameter
times the already constructed rank-one conifold variation.
-/

namespace BinomialPowerSums.FifthConifoldTranslations

open PeriodSubquotient DifferentialBound RelativePeriodAlgebra FifthComplex DifferentialMatrix
open FifthLocal FifthSolutionRingComparison FifthConifoldTransport
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] ConifoldModule.baseAlgebra ConifoldModule.logBaseAlgebra
attribute [local instance] FifthConifoldComplex.complexAlgebra FifthConifoldComplex.rationalTower
attribute [local instance] FifthConifoldComplex.complexDifferentialAlgebra FifthConifoldComplex.constantTower
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra FifthSolutionField.constantAlgebra
attribute [local instance] FifthSolutionField.constantTower
attribute [local instance] conifoldDifferential DifferentialFraction.differential
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 2000

local instance conifoldTranslationLaurentDifferential : Differential ConifoldField.Laurent :=
  ⟨CompanionJets.laurentD⟩
local instance conifoldTranslationFieldDifferential : Differential ConifoldField.Field :=
  ⟨ConifoldField.originalDerivative⟩
local instance : Algebra ConifoldRing (FractionRing ConifoldRing) := OreLocalization.instAlgebra
local instance : Algebra K (FractionRing ConifoldRing) :=
  OreLocalization.instAlgebra (R₀ := K) (R := ConifoldRing)

/-- Translation by an arbitrary complex constant in the conifold logarithm field. -/
def ambientTranslation (t : ℂ) : ConifoldField.Field ≃ₐ[K] ConifoldField.Field :=
  { (FormalLog.translation ConifoldField.Laurent
      (algebraMap ℂ ConifoldField.Laurent t)).toRingEquiv with
    commutes' := fun a => FormalLog.translation_coefficient ConifoldField.Laurent _
      (FifthConifoldComplex.baseMap a) }

private theorem ambientTranslation_map_add (t : ℂ) (a b : ConifoldField.Field) :
    ambientTranslation t (a+b) = ambientTranslation t a + ambientTranslation t b :=
  (ambientTranslation t).toRingEquiv.map_add a b

private theorem ambientTranslation_map_mul (t : ℂ) (a b : ConifoldField.Field) :
    ambientTranslation t (a*b) = ambientTranslation t a * ambientTranslation t b :=
  (ambientTranslation t).toRingEquiv.map_mul a b

private theorem conifoldTurn_map_add (a b : ConifoldField.Field) :
    ConifoldField.turn (a+b) = ConifoldField.turn a + ConifoldField.turn b :=
  ConifoldField.turn.toRingEquiv.map_add a b

private theorem conifoldTurn_map_mul (a b : ConifoldField.Field) :
    ConifoldField.turn (a*b) = ConifoldField.turn a * ConifoldField.turn b :=
  ConifoldField.turn.toRingEquiv.map_mul a b

theorem ambientTranslation_coefficient (t : ℂ) (a : ConifoldField.Laurent) :
    ambientTranslation t (ConifoldField.coefficient a) = ConifoldField.coefficient a :=
  FormalLog.translation_coefficient ConifoldField.Laurent _ a

theorem ambientTranslation_embed (t : ℂ) (a : PowerSeries ℂ) :
    ambientTranslation t (ConifoldField.embed a) = ConifoldField.embed a :=
  ambientTranslation_coefficient t _

theorem ambientTranslation_logarithm (t : ℂ) :
    ambientTranslation t ConifoldField.logarithm =
      ConifoldField.logarithm + algebraMap ℂ ConifoldField.Field t :=
  FormalLog.translation_log ConifoldField.Laurent _

private theorem laurent_constant_derivative (t : ℂ) :
    CompanionJets.laurentD (algebraMap ℂ ConifoldField.Laurent t) = 0 := by
  have he : algebraMap ℂ ConifoldField.Laurent t = PrimeJet.emb (PowerSeries.C t) := by
    rw [LaurentSeries.algebraMap_apply]
    exact (PowerSeries.coe_C t).symm
  rw [he,PrimeJet.deriv_emb,PowerSeries.derivative_C,map_zero]

private theorem conifold_constant_derivative (t : ℂ) :
    ConifoldField.originalDerivative (algebraMap ℂ ConifoldField.Field t) = 0 := by
  change ConifoldField.originalDerivative (ConifoldField.embed (PowerSeries.C t)) = 0
  rw [ConifoldField.originalDerivative,Derivation.smul_apply,ConifoldField.localDerivative_embed,
    PowerSeries.derivative_C,map_zero,smul_zero]

theorem ambientTranslation_differential (t : ℂ) (x : ConifoldField.Field) :
    (ambientTranslation t x)′ = ambientTranslation t x′ := by
  have h := FormalLog.derivative_translation ConifoldField.Laurent
    (PrimeJet.emb PowerSeries.X)⁻¹ (algebraMap ℂ ConifoldField.Laurent t)
    (laurent_constant_derivative t) x
  change (32 : ConifoldField.Field) * _ = ambientTranslation t (32 * _)
  rw [map_mul,map_ofNat]
  exact congrArg (32 * ·) h

@[simp] theorem ambientTranslation_zero (x : ConifoldField.Field) :
    ambientTranslation 0 x = x := by
  change FormalLog.translation _ (algebraMap ℂ ConifoldField.Laurent 0) x = x
  rw [map_zero,FormalLog.translation_zero]

theorem ambientTranslation_add (t u : ℂ) (x : ConifoldField.Field) :
    ambientTranslation (t+u) x = ambientTranslation t (ambientTranslation u x) := by
  change FormalLog.translation _ (algebraMap ℂ ConifoldField.Laurent (t+u)) x =
    FormalLog.translation _ (algebraMap ℂ ConifoldField.Laurent t)
      (FormalLog.translation _ (algebraMap ℂ ConifoldField.Laurent u) x)
  rw [(algebraMap ℂ ConifoldField.Laurent).map_add t u,FormalLog.translation_add]

@[simp] theorem ambientTranslation_one : ambientTranslation 1 = ambientTurn := by
  apply AlgEquiv.ext
  intro x
  change FormalLog.translation _ (algebraMap ℂ ConifoldField.Laurent 1) x =
    FormalLog.turn _ x
  rw [map_one,FormalLog.translation_one]

private theorem ambient_mem_ring (σ : ConifoldField.Field ≃ₐ[K] ConifoldField.Field)
    (hσ : ∀ x, (σ x)′ = σ x′) (x : ConifoldField.Field) (hx : x ∈ ConifoldRing) :
    σ x ∈ ConifoldRing := by
  let Y := FifthConifoldComplex.fundamentalUnit
  let Z := mapUnit σ.toRingHom Y
  let M := Y⁻¹*Z
  have hZ : derivative (Z : Matrix (Fin 4) (Fin 4) ConifoldField.Field) =
      FifthSolutionField.systemMatrix.map (algebraMap K ConifoldField.Field)*Z := by
    rw [mapUnit_val,derivative_map σ.toRingHom hσ,conifold_equation]
    change σ.toRingHom.mapMatrix (_*_) = _
    rw [map_mul]
    congr 1
    ext i j
    exact σ.commutes (FifthSolutionField.systemMatrix i j)
  have hM : derivative (M : Matrix (Fin 4) (Fin 4) ConifoldField.Field) = 0 :=
    transition_horizontal Y Z _ conifold_equation hZ
  have hc : ∀ i, ∃ a : K, coordinates M i = algebraMap K ConifoldField.Field a := by
    intro i
    obtain ⟨c,hc⟩ := FifthConifoldComplex.constants (coordinates M i)
      (coordinates_horizontal M hM i)
    exact ⟨algebraMap ℂ K c,hc.trans (IsScalarTower.algebraMap_apply ℂ K ConifoldField.Field c)⟩
  have he : Z = Y*M := by dsimp [M]; group
  have hmap : ConifoldRing.map σ.toAlgHom = ConifoldRing := by
    rw [image_solutionRing]
    change solutionRing (K := K) Z = solutionRing (K := K) Y
    rw [he,solutionRing_mul_eq Y M hc]
  have hm : σ x ∈ ConifoldRing.map σ.toAlgHom :=
    Subalgebra.mem_map.mpr ⟨x,hx,rfl⟩
  rwa [hmap] at hm

/-- The full constant translation action restricts to the actual solution ring. -/
def ringTranslation (t : ℂ) : ConifoldRing ≃ₐ[K] ConifoldRing where
  toFun x := ⟨ambientTranslation t x,
    ambient_mem_ring _ (ambientTranslation_differential t) x x.property⟩
  invFun x := ⟨ambientTranslation (-t) x,
    ambient_mem_ring _ (ambientTranslation_differential (-t)) x x.property⟩
  left_inv x := Subtype.ext (by
    change ambientTranslation (-t) (ambientTranslation t x) = (x : ConifoldField.Field)
    rw [← ambientTranslation_add,neg_add_cancel,ambientTranslation_zero])
  right_inv x := Subtype.ext (by
    change ambientTranslation t (ambientTranslation (-t) x) = (x : ConifoldField.Field)
    rw [← ambientTranslation_add,add_neg_cancel,ambientTranslation_zero])
  map_mul' x y := Subtype.ext (ambientTranslation_map_mul t x y)
  map_add' x y := Subtype.ext (ambientTranslation_map_add t x y)
  commutes' a := Subtype.ext ((ambientTranslation t).commutes a)

theorem ringTranslation_differential (t : ℂ) (x : ConifoldRing) :
    ringTranslation t x′ = (ringTranslation t x)′ :=
  Subtype.ext (ambientTranslation_differential t x).symm

def fractionTranslation (t : ℂ) : FractionRing ConifoldRing ≃ₐ[K] FractionRing ConifoldRing :=
  DifferentialFraction.equivalence (ringTranslation t)

theorem fractionTranslation_differential (t : ℂ) (x : FractionRing ConifoldRing) :
    fractionTranslation t x′ = (fractionTranslation t x)′ :=
  DifferentialFraction.equivalence_differential _ (ringTranslation_differential t) x

private theorem comparison_symm_differential (x : FifthSolutionField.Extension) :
    comparison.symm x′ = (comparison.symm x)′ := by
  apply comparison.injective
  simpa only [comparison.apply_symm_apply] using
    (comparison_differential (comparison.symm x)).symm

/-- The actual conifold one-parameter group, transported into the origin solution field. -/
def conifoldTranslation (t : ℂ) : FifthSolutionField.Automorphism :=
  ⟨comparison.symm.trans ((fractionTranslation t).trans comparison),by
    intro x
    change (comparison (fractionTranslation t (comparison.symm x)))′ =
      comparison (fractionTranslation t (comparison.symm x′))
    rw [← comparison_differential,← fractionTranslation_differential,
      comparison_symm_differential]⟩

theorem translation_pointMap (t : ℂ) (x : ConifoldRing) :
    (conifoldTranslation t).val (pointMap x) = pointMap (ringTranslation t x) := by
  change comparison (fractionTranslation t (comparison.symm
      (comparison (algebraMap ConifoldRing (FractionRing ConifoldRing) x)))) = _
  rw [comparison.symm_apply_apply]
  change comparison (DifferentialFraction.equivalence (ringTranslation t)
    (algebraMap ConifoldRing (FractionRing ConifoldRing) x)) = _
  rw [DifferentialFraction.equivalence_algebraMap]
  rfl

@[simp] theorem conifoldTranslation_zero : conifoldTranslation 0 = 1 := by
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  apply comparison.symm.injective
  change comparison.symm (comparison (fractionTranslation 0 (comparison.symm x))) =
    comparison.symm x
  rw [comparison.symm_apply_apply]
  obtain ⟨a,b,_,hab⟩ := IsFractionRing.div_surjective ConifoldRing (comparison.symm x)
  rw [← hab,map_div₀]
  simp only [fractionTranslation,DifferentialFraction.equivalence_algebraMap]
  have hzero (a : ConifoldRing) : ringTranslation 0 a = a :=
    Subtype.ext (ambientTranslation_zero a)
  rw [hzero,hzero]

theorem conifoldTranslation_add (t u : ℂ) :
    conifoldTranslation (t+u) = conifoldTranslation t * conifoldTranslation u := by
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  apply comparison.symm.injective
  change comparison.symm (comparison (fractionTranslation (t+u) (comparison.symm x))) =
    comparison.symm (comparison (fractionTranslation t (comparison.symm
      (comparison (fractionTranslation u (comparison.symm x))))))
  simp only [comparison.symm_apply_apply]
  obtain ⟨a,b,_,hab⟩ := IsFractionRing.div_surjective ConifoldRing (comparison.symm x)
  rw [← hab]
  simp only [map_div₀,fractionTranslation,DifferentialFraction.equivalence_algebraMap]
  have hadd (a : ConifoldRing) : ringTranslation (t+u) a =
      ringTranslation t (ringTranslation u a) := Subtype.ext (ambientTranslation_add t u a)
  rw [hadd,hadd]

@[simp] theorem conifoldTranslation_one : conifoldTranslation 1 = conifoldTurn := by
  have he : ringTranslation 1 = ringTurn := by
    apply AlgEquiv.ext
    intro a
    apply Subtype.ext
    change ambientTranslation 1 (a : ConifoldField.Field) = ambientTurn a
    rw [ambientTranslation_one]
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  change comparison (DifferentialFraction.equivalence (ringTranslation 1) (comparison.symm x)) =
    comparison (DifferentialFraction.equivalence ringTurn (comparison.symm x))
  rw [he]

/-- The additive complex group acts on the actual solution field at the conifold. -/
def conifoldTranslationHom : Multiplicative ℂ →* FifthSolutionField.Automorphism where
  toFun t := conifoldTranslation t.toAdd
  map_one' := conifoldTranslation_zero
  map_mul' t u := conifoldTranslation_add t.toAdd u.toAdd

private theorem scalar_solution_monomial
    {f : ConifoldModule.ScalarModule →ₗ[QK] ConifoldField.Field}
    (hf : ConifoldModule.connection.IsSolution f) (n : ℕ) :
    f (Submodule.Quotient.mk (Finsupp.single n (1 : QK))) =
      (ConifoldField.originalDerivative^[n]) (f ConifoldModule.identityClass) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← FrobeniusVariations.scalar_derivative_monomial _ n,← hf,ih,
      Function.iterate_succ_apply']
    rfl

private theorem scalar_solution_ext
    {f g : ConifoldModule.ScalarModule →ₗ[QK] ConifoldField.Field}
    (hf : ConifoldModule.connection.IsSolution f)
    (hg : ConifoldModule.connection.IsSolution g)
    (he : f ConifoldModule.identityClass = g ConifoldModule.identityClass) : f = g := by
  let S := (differentialRightProduct
    (differentialCoefficients FifthFrobenius.rationalOperator)).range
  have hcomp : f.comp S.mkQ = g.comp S.mkQ := by
    apply Finsupp.lhom_ext
    intro n a
    rw [show Finsupp.single n a = a • Finsupp.single n (1 : QK) by
      simp only [Finsupp.smul_single,smul_eq_mul,mul_one],LinearMap.map_smul,LinearMap.map_smul]
    congr 1
    change f (Submodule.Quotient.mk (Finsupp.single n (1 : QK))) =
      g (Submodule.Quotient.mk (Finsupp.single n (1 : QK)))
    rw [scalar_solution_monomial hf,scalar_solution_monomial hg,he]
  apply LinearMap.ext
  intro x
  obtain ⟨P,rfl⟩ := S.mkQ_surjective x
  exact LinearMap.congr_fun hcomp P

/-- The affine logarithm law on each actual scalar solution. -/
theorem realization_translation (t : ℂ) (p : ConifoldModule.Parameters) :
    ambientTranslation t (ConifoldField.realization p) =
      ConifoldField.realization p + algebraMap ℂ ConifoldField.Field t *
        ConifoldField.realization (ConifoldModule.parameterVariation p) := by
  rw [ConifoldModule.realization_parameterVariation]
  change ambientTranslation t (ConifoldField.pairMap (FormalLog.ofCoefficients p.val)) =
    ConifoldField.pairMap (FormalLog.ofCoefficients p.val) +
      algebraMap ℂ ConifoldField.Field t *
        (ConifoldField.turn (ConifoldField.pairMap (FormalLog.ofCoefficients p.val)) -
          ConifoldField.pairMap (FormalLog.ofCoefficients p.val))
  simp only [ConifoldField.pairMap,LinearMap.coe_mk,AddHom.coe_mk,
    FormalLog.ofCoefficients,ambientTranslation_map_add,ambientTranslation_map_mul,
    conifoldTurn_map_add,conifoldTurn_map_mul,
    ambientTranslation_embed,
    ambientTranslation_logarithm,ConifoldField.turn_embed,ConifoldField.turn_logarithm]
  ring

theorem scalarFunctional_translation (t : ℂ) (p : ConifoldModule.Parameters)
    (x : ConifoldModule.ScalarModule) :
    ambientTranslation t (ConifoldModule.scalarFunctional p x) =
      ConifoldModule.scalarFunctional p x + algebraMap ℂ ConifoldField.Field t *
        ConifoldModule.scalarFunctional (ConifoldModule.parameterVariation p) x := by
  let f := ((ambientTranslation t).restrictScalars QK).toLinearMap.comp
    (ConifoldModule.scalarFunctional p)
  let g := ConifoldModule.scalarFunctional p +
    (algebraMap ℂ ConifoldField.Field t) •
      ConifoldModule.scalarFunctional (ConifoldModule.parameterVariation p)
  have hf : ConifoldModule.connection.IsSolution f := by
    intro v
    change (ambientTranslation t (ConifoldModule.scalarFunctional p v))′ =
      ambientTranslation t (ConifoldModule.scalarFunctional p (ConifoldModule.connection.deriv v))
    rw [ambientTranslation_differential,ConifoldModule.scalarFunctional_solution]
  have hg : ConifoldModule.connection.IsSolution g := by
    intro v
    change ConifoldField.originalDerivative
      (ConifoldModule.scalarFunctional p v + algebraMap ℂ ConifoldField.Field t *
        ConifoldModule.scalarFunctional (ConifoldModule.parameterVariation p) v) =
      ConifoldModule.scalarFunctional p (ConifoldModule.connection.deriv v) +
        algebraMap ℂ ConifoldField.Field t *
          ConifoldModule.scalarFunctional (ConifoldModule.parameterVariation p)
            (ConifoldModule.connection.deriv v)
    rw [Derivation.map_add,Derivation.leibniz,conifold_constant_derivative]
    simp only [smul_eq_mul,mul_zero,add_zero]
    exact congrArg₂ (fun a b : ConifoldField.Field => a +
      algebraMap ℂ ConifoldField.Field t * b)
      (ConifoldModule.scalarFunctional_solution p v)
      (ConifoldModule.scalarFunctional_solution (ConifoldModule.parameterVariation p) v)
  have he : f = g := scalar_solution_ext hf hg (by
    change ambientTranslation t (ConifoldModule.scalarFunctional p ConifoldModule.identityClass) =
      ConifoldModule.scalarFunctional p ConifoldModule.identityClass +
        algebraMap ℂ ConifoldField.Field t * ConifoldModule.scalarFunctional
          (ConifoldModule.parameterVariation p) ConifoldModule.identityClass
    simp only [ConifoldModule.scalarFunctional_value]
    exact realization_translation t p)
  exact LinearMap.congr_fun he x

theorem complexFunctional_translation (t : ℂ) (p : ConifoldModule.Parameters)
    (v : FifthComplex.Module) :
    ambientTranslation t (complexFunctional p v) =
      complexFunctional p v + algebraMap ℂ ConifoldField.Field t *
        complexFunctional (ConifoldModule.parameterVariation p) v := by
  change ambientTranslation t (∑ i, algebraMap K ConifoldField.Field (v i)*
      ConifoldModule.scalarFunctional p (rationalBasis i)) =
    (∑ i, algebraMap K ConifoldField.Field (v i)*
      ConifoldModule.scalarFunctional p (rationalBasis i)) +
      algebraMap ℂ ConifoldField.Field t *
        ∑ i, algebraMap K ConifoldField.Field (v i)*
          ConifoldModule.scalarFunctional (ConifoldModule.parameterVariation p) (rationalBasis i)
  rw [map_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,(ambientTranslation t).commutes,scalarFunctional_translation]
  ring

private theorem pointMap_map_mul (a b : ConifoldRing) :
    pointMap (a*b) = pointMap a * pointMap b := pointMap.toRingHom.map_mul a b

private theorem pointMap_map_add (a b : ConifoldRing) :
    pointMap (a+b) = pointMap a + pointMap b := pointMap.toRingHom.map_add a b

/-- The action on the complete transported horizontal system is exactly
`1 + t N`, with the same nonzero square-zero rank-one variation as at `t=1`. -/
theorem transported_system_translation (t : ℂ) (p : ConifoldModule.Parameters)
    (v : FifthComplex.Module) :
    (conifoldTranslation t).val (transportedSystem p v) =
      transportedSystem p v + algebraMap ℂ FifthSolutionField.Extension t *
        transportedVariation p v := by
  change (conifoldTranslation t).val (pointMap _) = pointMap _ +
    algebraMap ℂ FifthSolutionField.Extension t * pointMap _
  rw [translation_pointMap]
  have hc : pointMap (algebraMap K ConifoldRing (algebraMap ℂ K t)) =
      algebraMap ℂ FifthSolutionField.Extension t := by
    rw [pointMap.commutes,← IsScalarTower.algebraMap_apply ℂ K FifthSolutionField.Extension]
  rw [← hc,← pointMap_map_mul,← pointMap_map_add]
  apply congrArg pointMap
  apply Subtype.ext
  change ambientTranslation t (complexFunctional p v) = complexFunctional p v +
    algebraMap K ConifoldField.Field (algebraMap ℂ K t) *
      complexFunctional (ConifoldModule.parameterVariation p) v
  rw [← IsScalarTower.algebraMap_apply ℂ K ConifoldField.Field]
  exact complexFunctional_translation t p v

/-- Distinct complex parameters induce distinct automorphisms. -/
theorem conifoldTranslation_injective : Function.Injective conifoldTranslation := by
  classical
  intro t u he
  obtain ⟨v,hv⟩ : ∃ v, transportedVariation ConifoldModule.logarithmicPoint v ≠ 0 := by
    by_contra! h
    apply transported_variation_ne_zero
    funext v
    exact h v
  have h := congrArg (fun σ : FifthSolutionField.Automorphism =>
    σ.val (transportedSystem ConifoldModule.logarithmicPoint v)) he
  rw [transported_system_translation,transported_system_translation] at h
  exact (algebraMap ℂ FifthSolutionField.Extension).injective
    (mul_right_cancel₀ hv (add_left_cancel h))

theorem conifoldTranslationHom_injective : Function.Injective conifoldTranslationHom := by
  intro t u h
  exact Multiplicative.ext (conifoldTranslation_injective h)

end
end BinomialPowerSums.FifthConifoldTranslations
