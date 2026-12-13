import BinomialPowerSums.FifthSolutionRingComparison

/-!
# The conifold turn inside the actual origin solution field

The generated-field comparison transports the conifold logarithm turn
to a genuine differential automorphism of the published origin field.
On a complete transported horizontal system, its variation is nonzero,
has rank one, and has square zero. No assertion about the full Galois
group is used or made.
-/

namespace BinomialPowerSums.FifthConifoldTransport

open PeriodSubquotient RelativePeriodAlgebra FifthComplex DifferentialMatrix
open FifthLocal FifthSolutionRingComparison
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

local instance : Differential ConifoldField.Field := ⟨ConifoldField.originalDerivative⟩
local instance : Algebra ConifoldRing (FractionRing ConifoldRing) := OreLocalization.instAlgebra
local instance : Algebra K (FractionRing ConifoldRing) :=
  OreLocalization.instAlgebra (R₀ := K) (R := ConifoldRing)

/-- The actual conifold turn fixes the complex parameter field. -/
def ambientTurn : ConifoldField.Field ≃ₐ[K] ConifoldField.Field :=
  { ConifoldField.turn.toRingEquiv with
    commutes' := fun a => FormalLog.turn_coefficient ConifoldField.Laurent
      (FifthConifoldComplex.baseMap a) }

theorem ambientTurn_differential (x : ConifoldField.Field) :
    (ambientTurn x)′ = ambientTurn x′ := ConifoldModule.monodromy_differential x

private theorem inverse_differential (σ : ConifoldField.Field ≃ₐ[K] ConifoldField.Field)
    (hσ : ∀ x, (σ x)′ = σ x′) (x : ConifoldField.Field) :
    (σ.symm x)′ = σ.symm x′ := by
  have h := congrArg σ.symm (hσ (σ.symm x))
  simpa only [AlgEquiv.apply_symm_apply,AlgEquiv.symm_apply_apply] using h.symm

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

/-- Restriction of the actual local turn to its generated solution ring. -/
def ringTurn : ConifoldRing ≃ₐ[K] ConifoldRing where
  toFun x := ⟨ambientTurn x,ambient_mem_ring ambientTurn ambientTurn_differential x x.property⟩
  invFun x := ⟨ambientTurn.symm x,ambient_mem_ring ambientTurn.symm
    (inverse_differential ambientTurn ambientTurn_differential) x x.property⟩
  left_inv x := Subtype.ext (ambientTurn.symm_apply_apply x)
  right_inv x := Subtype.ext (ambientTurn.apply_symm_apply x)
  map_mul' x y := Subtype.ext (map_mul ambientTurn (x : ConifoldField.Field) y)
  map_add' x y := Subtype.ext (map_add ambientTurn (x : ConifoldField.Field) y)
  commutes' a := Subtype.ext (ambientTurn.commutes a)

theorem ringTurn_differential (x : ConifoldRing) : ringTurn x′ = (ringTurn x)′ :=
  Subtype.ext (ambientTurn_differential x).symm

def fractionTurn : FractionRing ConifoldRing ≃ₐ[K] FractionRing ConifoldRing :=
  DifferentialFraction.equivalence ringTurn

theorem fractionTurn_differential (x : FractionRing ConifoldRing) :
    fractionTurn x′ = (fractionTurn x)′ :=
  DifferentialFraction.equivalence_differential ringTurn ringTurn_differential x

/-- A proved comparison, chosen once for the transported local action. -/
def comparison : FractionRing ConifoldRing ≃ₐ[K] FifthSolutionField.Extension :=
  Classical.choose conifold_to_origin_differential_equivalence

theorem comparison_differential (x : FractionRing ConifoldRing) :
    comparison x′ = (comparison x)′ :=
  Classical.choose_spec conifold_to_origin_differential_equivalence x

private theorem comparison_symm_differential (x : FifthSolutionField.Extension) :
    comparison.symm x′ = (comparison.symm x)′ := by
  apply comparison.injective
  simpa only [comparison.apply_symm_apply] using
    (comparison_differential (comparison.symm x)).symm

/-- The conifold turn is an actual differential automorphism of the
published origin solution field. -/
def conifoldTurn : FifthSolutionField.Automorphism :=
  ⟨comparison.symm.trans (fractionTurn.trans comparison),by
    intro x
    change (comparison (fractionTurn (comparison.symm x)))′ =
      comparison (fractionTurn (comparison.symm x′))
    rw [← comparison_differential,← fractionTurn_differential,
      comparison_symm_differential]⟩

/-- Inclusion of conifold ring values into the common origin field. -/
def pointMap : ConifoldRing →ₐ[K] FifthSolutionField.Extension :=
  comparison.toAlgHom.comp (DifferentialFraction.inclusion (K := K) (R := ConifoldRing))

theorem pointMap_injective : Function.Injective pointMap :=
  comparison.injective.comp (IsFractionRing.injective ConifoldRing (FractionRing ConifoldRing))

theorem pointMap_differential (x : ConifoldRing) : pointMap x′ = (pointMap x)′ := by
  change comparison (algebraMap ConifoldRing (FractionRing ConifoldRing) x′) =
    (comparison (algebraMap ConifoldRing (FractionRing ConifoldRing) x))′
  rw [← comparison_differential,DifferentialFraction.derivative_algebraMap]

theorem turn_pointMap (x : ConifoldRing) :
    conifoldTurn.val (pointMap x) = pointMap (ringTurn x) := by
  change comparison (fractionTurn (comparison.symm
      (comparison (algebraMap ConifoldRing (FractionRing ConifoldRing) x)))) = _
  rw [comparison.symm_apply_apply]
  change comparison (DifferentialFraction.equivalence ringTurn
    (algebraMap ConifoldRing (FractionRing ConifoldRing) x)) = _
  rw [DifferentialFraction.equivalence_algebraMap]
  rfl

/-- The parameterized conifold functionals extended to the complex module. -/
def complexFunctional (p : ConifoldModule.Parameters) :
    FifthComplex.Module →ₗ[K] ConifoldField.Field :=
  Connection.extendFunctional rationalBasis (ConifoldModule.scalarFunctional p)

theorem complexFunctional_solution (p : ConifoldModule.Parameters) :
    connection.IsSolution (complexFunctional p) :=
  Connection.extend_solution FifthFrobenius.Full.connection rationalBasis
    (ConifoldModule.scalarFunctional_solution p)

private def complexFunctions : ConifoldModule.Parameters →ₗ[ℂ]
    (FifthComplex.Module → ConifoldField.Field) where
  toFun p := complexFunctional p
  map_add' p q := by
    funext v
    change (∑ i, algebraMap K ConifoldField.Field (v i)*
      ConifoldModule.functionals (p+q) (rationalBasis i)) = _
    simp only [map_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    rfl
  map_smul' c p := by
    funext v
    simp only [RingHom.id_apply,Pi.smul_apply,Algebra.smul_def]
    change (∑ i, algebraMap K ConifoldField.Field (v i)*
      ConifoldModule.functionals (c • p) (rationalBasis i)) =
      algebraMap ℂ ConifoldField.Field c * ∑ i,
        algebraMap K ConifoldField.Field (v i)*ConifoldModule.functionals p (rationalBasis i)
    rw [ConifoldModule.functionals.map_smul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply,Algebra.smul_def]
    ring

private theorem complexFunctions_injective : Function.Injective complexFunctions := by
  intro p q h
  apply ConifoldModule.functionals_injective
  funext x
  change ConifoldModule.scalarFunctional p x = ConifoldModule.scalarFunctional q x
  have hh := congrFun h (Connection.inclusion rationalBasis x)
  change Connection.extendFunctional rationalBasis (ConifoldModule.scalarFunctional p)
      (Connection.inclusion rationalBasis x) =
    Connection.extendFunctional rationalBasis (ConifoldModule.scalarFunctional q)
      (Connection.inclusion rationalBasis x) at hh
  simpa only [Connection.extendFunctional_inclusion] using hh

private theorem basis_value_mem (i : Fin 4) (v : FifthComplex.Module) :
    FifthConifoldComplex.functional i v ∈ ConifoldRing := by
  rw [← (Pi.basisFun K (Fin 4)).sum_repr v,map_sum]
  apply ConifoldRing.sum_mem
  intro j _
  rw [(FifthConifoldComplex.functional i).map_smul]
  simp only [Pi.basisFun_repr,Pi.basisFun_apply,Algebra.smul_def]
  change algebraMap K ConifoldField.Field (v j)*
    FifthConifoldComplex.fundamentalMatrix j i ∈ ConifoldRing
  rw [← FifthConifoldComplex.fundamentalUnit_val]
  exact ConifoldRing.mul_mem (ConifoldRing.algebraMap_mem _)
    (coordinate_mem_solutionRing FifthConifoldComplex.fundamentalUnit (.inl (j,i)))

private theorem functional_mem (p : ConifoldModule.Parameters) (v : FifthComplex.Module) :
    complexFunctional p v ∈ ConifoldRing := by
  have he : complexFunctional p v = ∑ i, algebraMap ℂ ConifoldField.Field
      (ConifoldModule.parameterBasis.repr p i)*FifthConifoldComplex.functional i v := by
    change complexFunctions p v = _
    conv_lhs => rw [← ConifoldModule.parameterBasis.sum_repr p]
    simp only [map_sum,map_smul,Finset.sum_apply,Algebra.smul_def]
    rfl
  rw [he]
  apply ConifoldRing.sum_mem
  intro i _
  apply ConifoldRing.mul_mem ?_ (basis_value_mem i v)
  rw [IsScalarTower.algebraMap_apply ℂ K ConifoldField.Field]
  exact ConifoldRing.algebraMap_mem _

private def ringFunctional (p : ConifoldModule.Parameters) :
    FifthComplex.Module →ₗ[K] ConifoldRing :=
  (complexFunctional p).codRestrict ConifoldRing.toSubmodule (functional_mem p)

private def ringFunctions : ConifoldModule.Parameters →ₗ[ℂ]
    (FifthComplex.Module → ConifoldRing) where
  toFun p v := ringFunctional p v
  map_add' p q := by
    funext v
    apply Subtype.ext
    exact congrFun (complexFunctions.map_add p q) v
  map_smul' c p := by
    funext v
    apply Subtype.ext
    exact congrFun (complexFunctions.map_smul c p) v

private def transportFunctions : (FifthComplex.Module → ConifoldRing) →ₗ[ℂ]
    (FifthComplex.Module → FifthSolutionField.Extension) where
  toFun f v := pointMap (f v)
  map_add' f g := by funext v; exact map_add pointMap (f v) (g v)
  map_smul' c f := by
    funext v
    exact (pointMap.restrictScalars ℂ).toLinearMap.map_smul c (f v)

/-- The complete conifold solution family, now valued in the actual origin field. -/
def transportedSystem : ConifoldModule.Parameters →ₗ[ℂ]
    (FifthComplex.Module → FifthSolutionField.Extension) := transportFunctions.comp ringFunctions

def transportedFunctional (p : ConifoldModule.Parameters) :
    FifthComplex.Module →ₗ[K] FifthSolutionField.Extension :=
  pointMap.toLinearMap.comp (ringFunctional p)

theorem transportedSystem_injective : Function.Injective transportedSystem := by
  intro p q h
  apply complexFunctions_injective
  funext v
  have hh := pointMap_injective (congrFun h v)
  exact congrArg Subtype.val hh

theorem transportedFunctional_solution (p : ConifoldModule.Parameters) :
    connection.IsSolution (transportedFunctional p) := by
  intro v
  change (pointMap (ringFunctional p v))′ = pointMap (ringFunctional p (connection.deriv v))
  rw [← pointMap_differential]
  congr 1
  apply Subtype.ext
  exact complexFunctional_solution p v

local instance : SMulCommClass K FifthSolutionField.Extension FifthSolutionField.Extension where
  smul_comm a b x := by
    simp only [Algebra.smul_def]
    ring

local instance : _root_.Module FifthSolutionField.Extension
    (FifthComplex.Module →ₗ[K] FifthSolutionField.Extension) := LinearMap.module

local instance : _root_.Module FifthSolutionField.Extension
    (Fin 4 → FifthSolutionField.Extension) := Pi.module _ _ _

private def evaluateBasis :
    (FifthComplex.Module →ₗ[K] FifthSolutionField.Extension) →ₗ[FifthSolutionField.Extension]
      (Fin 4 → FifthSolutionField.Extension) where
  toFun f i := f (Pi.single i 1)
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

/-- The transported four solutions are a full fundamental system. -/
theorem transported_basis_independent : LinearIndependent FifthSolutionField.Extension
    (fun i : Fin 4 => transportedFunctional (ConifoldModule.parameterBasis i)) := by
  apply LinearIndependent.of_comp evaluateBasis
  change LinearIndependent FifthSolutionField.Extension
    (fun i => evaluateBasis (transportedFunctional (ConifoldModule.parameterBasis i)))
  let Y := mapUnit pointMap.toRingHom (ringMatrix (K := K) FifthConifoldComplex.fundamentalUnit)
  have he : (fun i => evaluateBasis (transportedFunctional (ConifoldModule.parameterBasis i))) =
      (Y : Matrix (Fin 4) (Fin 4) FifthSolutionField.Extension).col := by
    funext i j
    apply congrArg pointMap
    apply Subtype.ext
    change FifthConifoldComplex.fundamentalMatrix j i =
      (FifthConifoldComplex.fundamentalUnit : Matrix (Fin 4) (Fin 4) ConifoldField.Field) j i
    rw [FifthConifoldComplex.fundamentalUnit_val]
  rw [he]
  exact Matrix.linearIndependent_cols_iff_isUnit.mpr Y.isUnit

theorem transported_basis_span : Submodule.span FifthSolutionField.Extension
    (Set.range (fun i : Fin 4 => transportedFunctional (ConifoldModule.parameterBasis i))) = ⊤ := by
  apply transported_basis_independent.span_eq_top_of_card_eq_finrank
  rw [_root_.Module.finrank_linearMap_self,FifthComplex.rank_four]
  rfl

private theorem complex_variation (p : ConifoldModule.Parameters) (v : FifthComplex.Module) :
    ambientTurn (complexFunctional p v)-complexFunctional p v =
      complexFunctional (ConifoldModule.parameterVariation p) v := by
  have hp (x : FifthComplex.RationalModule) :
      ambientTurn (ConifoldModule.functionals p x)-ConifoldModule.functionals p x =
        ConifoldModule.functionals (ConifoldModule.parameterVariation p) x :=
    congrFun (ConifoldModule.functionals_parameterVariation p) x
  change ambientTurn (∑ i, algebraMap K ConifoldField.Field (v i)*
      ConifoldModule.functionals p (rationalBasis i)) -
    (∑ i, algebraMap K ConifoldField.Field (v i)*ConifoldModule.functionals p (rationalBasis i)) =
      ∑ i, algebraMap K ConifoldField.Field (v i)*
        ConifoldModule.functionals (ConifoldModule.parameterVariation p) (rationalBasis i)
  rw [map_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,ambientTurn.commutes,← mul_sub,hp]

/-- The actual automorphism retains exactly the original conifold variation. -/
theorem transported_system_turn (p : ConifoldModule.Parameters) (v : FifthComplex.Module) :
    conifoldTurn.val (transportedSystem p v)-transportedSystem p v =
      transportedSystem (ConifoldModule.parameterVariation p) v := by
  change conifoldTurn.val (pointMap (ringFunctional p v))-pointMap (ringFunctional p v) =
    pointMap (ringFunctional (ConifoldModule.parameterVariation p) v)
  rw [turn_pointMap,← map_sub]
  apply congrArg pointMap
  apply Subtype.ext
  exact complex_variation p v

/-- Variation on the complete transported horizontal system. -/
def transportedVariation : ConifoldModule.Parameters →ₗ[ℂ]
    (FifthComplex.Module → FifthSolutionField.Extension) :=
  transportedSystem.comp ConifoldModule.parameterVariation

private theorem parameterVariation_formula (p : ConifoldModule.Parameters) :
    ConifoldModule.parameterVariation p =
      p.val.2 1 • ConifoldModule.parameterVariation ConifoldModule.logarithmicPoint := by
  apply ConifoldModule.functionals_injective
  rw [← ConifoldModule.functionals_parameterVariation,ConifoldModule.functionals.map_smul,
    ← ConifoldModule.functionals_parameterVariation,ConifoldModule.moduleVariation_formula]

theorem transported_variation_formula (p : ConifoldModule.Parameters) :
    transportedVariation p = p.val.2 1 • transportedVariation ConifoldModule.logarithmicPoint := by
  change transportedSystem (ConifoldModule.parameterVariation p) =
    p.val.2 1 • transportedSystem (ConifoldModule.parameterVariation ConifoldModule.logarithmicPoint)
  rw [parameterVariation_formula,transportedSystem.map_smul]

theorem transported_variation_ne_zero :
    transportedVariation ConifoldModule.logarithmicPoint ≠ 0 := by
  intro hz
  have hp : ConifoldModule.parameterVariation ConifoldModule.logarithmicPoint = 0 :=
    transportedSystem_injective (hz.trans transportedSystem.map_zero.symm)
  apply ConifoldModule.moduleVariation_top_ne_zero
  rw [ConifoldModule.functionals_parameterVariation,hp,map_zero]

theorem transported_variation_rank :
    _root_.Module.finrank ℂ (LinearMap.range transportedVariation) = 1 := by
  have hr : LinearMap.range transportedVariation =
      Submodule.span ℂ {transportedVariation ConifoldModule.logarithmicPoint} := by
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      exact Submodule.mem_span_singleton.mpr
        ⟨p.val.2 1,(transported_variation_formula p).symm⟩
    · intro hy
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
      exact ⟨c • ConifoldModule.logarithmicPoint,
        transportedVariation.map_smul c ConifoldModule.logarithmicPoint⟩
  rw [hr]
  exact finrank_span_singleton transported_variation_ne_zero

theorem transported_variation_square_zero (p : ConifoldModule.Parameters)
    (v : FifthComplex.Module) :
    conifoldTurn.val (transportedVariation p v)-transportedVariation p v = 0 := by
  change conifoldTurn.val (transportedSystem (ConifoldModule.parameterVariation p) v)-
    transportedSystem (ConifoldModule.parameterVariation p) v = 0
  rw [transported_system_turn]
  have hz : ConifoldModule.parameterVariation (ConifoldModule.parameterVariation p) = 0 := by
    apply Subtype.ext
    exact FifthLocal.variation_square_zero p
  rw [hz,map_zero]
  rfl

theorem conifoldTurn_ne_one : conifoldTurn ≠ 1 := by
  intro h
  apply transported_variation_ne_zero
  funext v
  change transportedSystem (ConifoldModule.parameterVariation ConifoldModule.logarithmicPoint) v = 0
  rw [← transported_system_turn,h]
  exact sub_self _

end
end BinomialPowerSums.FifthConifoldTransport
