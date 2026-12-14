import BinomialPowerSums.QuarticSolutionField

/-!
# Faithful constant matrices of actual ordinary quartic differential automorphisms

Automorphisms of the finitely generated solution field act on its complete
horizontal system by unique complex matrices. The action is faithful and
respects multiplication. These are automorphisms of the generated field,
not merely restrictions of automorphisms of the much larger Laurent field.
-/

namespace BinomialPowerSums.QuarticSolutionField

open PeriodSubquotient DifferentialBound RelativePeriodAlgebra FifthComplex QuarticComplex
open scoped Differential PowerSeries LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] logarithmAlgebra rationalLogarithmTower laurentLogarithmTower
attribute [local instance] logarithmDifferentialAlgebra
attribute [local instance] QuarticJet.Frobenius.baseAlgebra QuarticJet.Frobenius.logBaseAlgebra
attribute [local instance] baseAlgebra inclusionAlgebra baseInclusionTower
attribute [local instance] differential differentialAlgebra inclusionDifferentialAlgebra
attribute [local instance] constantAlgebra constantTower constantInclusionTower
set_option backward.isDefEq.respectTransparency false

local instance quarticActionLaurentDifferential : Differential L := ⟨CompanionJets.laurentD⟩
local instance quarticActionLogDifferential : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance quarticActionLaurentCharZero : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

/-- All differential automorphisms of the actual generated extension over ℂ(z). -/
def automorphisms : Subgroup (Extension ≃ₐ[K] Extension) where
  carrier := {σ | ∀ x : Extension, (σ x)′ = σ x′}
  one_mem' := by intro x; rfl
  mul_mem' := by
    intro σ τ hσ hτ x
    change (σ (τ x))′ = σ (τ x′)
    rw [hσ,hτ]
  inv_mem' := by
    intro σ hσ x
    have h := congrArg σ.symm (hσ (σ.symm x))
    simpa only [AlgEquiv.aut_inv,AlgEquiv.apply_symm_apply,AlgEquiv.symm_apply_apply] using h.symm

abbrev Automorphism := automorphisms

theorem automorphism_constant (σ : Automorphism) (c : ℂ) :
    σ.val (algebraMap ℂ Extension c) = algebraMap ℂ Extension c :=
  σ.val.commutes (algebraMap ℂ K c)

def actedFunctional (σ : Automorphism) (i : Fin 3) :
    QuarticComplex.Module →ₗ[K] Extension :=
  σ.val.toLinearMap.comp (basisFunctional i)

theorem actedFunctional_solution (σ : Automorphism) (i : Fin 3) :
    connection.IsSolution (actedFunctional σ i) := by
  intro v
  change (σ.val (basisFunctional i v))′ =
    σ.val (basisFunctional i (connection.deriv v))
  rw [σ.property,basisFunctional_solution i]

theorem exists_coordinates (σ : Automorphism) (j : Fin 3) :
    ∃ a : Fin 3 → ℂ, ∀ v : QuarticComplex.Module,
      σ.val (basisFunctional j v) =
        ∑ i, algebraMap ℂ Extension (a i)*basisFunctional i v :=
  Connection.constant_coordinates connection basisFunctional basisFunctional_solution
    basisFunctional_independent basisFunctional_span (fun a ha => (constants a).mp ha)
    (actedFunctional σ j) (actedFunctional_solution σ j)

/-- Column `j` contains the constant coordinates of the image of solution `j`. -/
def actionMatrix (σ : Automorphism) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => Classical.choose (exists_coordinates σ j) i

theorem action_formula (σ : Automorphism) (j : Fin 3) (v : QuarticComplex.Module) :
    σ.val (basisFunctional j v) =
      ∑ i, algebraMap ℂ Extension (actionMatrix σ i j)*basisFunctional i v :=
  Classical.choose_spec (exists_coordinates σ j) v

private theorem coordinates_unique (a b : Fin 3 → ℂ)
    (he : ∀ v : QuarticComplex.Module,
      (∑ i, algebraMap ℂ Extension (a i)*basisFunctional i v) =
        ∑ i, algebraMap ℂ Extension (b i)*basisFunctional i v) : a = b := by
  have hsum : Fintype.linearCombination Extension basisFunctional
      (fun i => algebraMap ℂ Extension (a i)) =
      Fintype.linearCombination Extension basisFunctional
        (fun i => algebraMap ℂ Extension (b i)) := by
    apply LinearMap.ext
    intro v
    simpa only [Fintype.linearCombination_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul] using he v
  have hab : (fun i => algebraMap ℂ Extension (a i)) =
      (fun i => algebraMap ℂ Extension (b i)) :=
    basisFunctional_independent.fintypeLinearCombination_injective hsum
  funext i
  exact (algebraMap ℂ Extension).injective (congrFun hab i)

theorem actionMatrix_unique (σ : Automorphism) (j : Fin 3) (a : Fin 3 → ℂ)
    (ha : ∀ v : QuarticComplex.Module, σ.val (basisFunctional j v) =
      ∑ i, algebraMap ℂ Extension (a i)*basisFunctional i v) :
    (fun i => actionMatrix σ i j) = a :=
  coordinates_unique _ _ (fun v => (action_formula σ j v).symm.trans (ha v))

@[simp] theorem actionMatrix_one : actionMatrix 1 = 1 := by
  ext i j
  have h := actionMatrix_unique 1 j (fun k => (1 : Matrix (Fin 3) (Fin 3) ℂ) k j)
    (fun v => by simp [Matrix.one_apply])
  exact congrFun h i

/-- The constant matrices give a representation, with the usual order of multiplication. -/
theorem actionMatrix_mul (σ τ : Automorphism) :
    actionMatrix (σ*τ) = actionMatrix σ*actionMatrix τ := by
  ext i j
  have h := actionMatrix_unique (σ*τ) j
    (fun k => (actionMatrix σ*actionMatrix τ) k j) (fun v => ?_)
  · exact congrFun h i
  change σ.val (τ.val (basisFunctional j v)) = _
  rw [action_formula]
  simp only [map_sum,map_mul,automorphism_constant,action_formula,Matrix.mul_apply,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem actionMatrix_mul_inverse (σ : Automorphism) :
    actionMatrix σ*actionMatrix σ⁻¹ = 1 := by
  rw [← actionMatrix_mul,mul_inv_cancel,actionMatrix_one]

theorem actionMatrix_inverse_mul (σ : Automorphism) :
    actionMatrix σ⁻¹*actionMatrix σ = 1 := by
  rw [← actionMatrix_mul,inv_mul_cancel,actionMatrix_one]

/-- The matrix action detects the entire differential automorphism. -/
theorem actionMatrix_injective : Function.Injective actionMatrix := by
  intro σ τ he
  have hhom : σ.val.toAlgHom = τ.val.toAlgHom := by
    apply IntermediateField.adjoin_algHom_ext
    rintro _ ⟨⟨i,v⟩,rfl⟩
    change σ.val (basisFunctional i v) = τ.val (basisFunctional i v)
    rw [action_formula,action_formula,he]
  apply Subtype.ext
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hhom x

/-- The faithful representation of the actual differential automorphism
group by invertible complex three-by-three matrices. -/
def representation : Automorphism →* (Matrix (Fin 3) (Fin 3) ℂ)ˣ where
  toFun σ :=
    { val := actionMatrix σ
      inv := actionMatrix σ⁻¹
      val_inv := actionMatrix_mul_inverse σ
      inv_val := actionMatrix_inverse_mul σ }
  map_one' := Units.ext actionMatrix_one
  map_mul' σ τ := Units.ext (actionMatrix_mul σ τ)

theorem representation_injective : Function.Injective representation := by
  intro σ τ h
  exact actionMatrix_injective (congrArg Units.val h)

private theorem ambient_inverse_differential (σ : E ≃ₐ[K] E)
    (hσ : ∀ x : E, (σ x)′ = σ x′) (x : E) : (σ.symm x)′ = σ.symm x′ := by
  have h := congrArg σ.symm (hσ (σ.symm x))
  simpa only [AlgEquiv.apply_symm_apply,AlgEquiv.symm_apply_apply] using h.symm

/-- Ambient differential automorphisms preserve the actual generated field. -/
theorem ambient_automorphism_mem (σ : E ≃ₐ[K] E)
    (hσ : ∀ x : E, (σ x)′ = σ x′) (x : E) (hx : x ∈ field) : σ x ∈ field := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i,v⟩,rfl⟩ := hx
    let f : QuarticComplex.Module →ₗ[K] E := σ.toLinearMap.comp (functional i)
    have hf : connection.IsSolution f := by
      intro w
      change (σ (functional i w))′ = σ (functional i (connection.deriv w))
      rw [hσ,functional_solution i]
    exact every_solution_value f hf v
  | algebraMap a => rw [σ.commutes]; exact field.algebraMap_mem a
  | add x y _ _ hx hy => rw [map_add]; exact field.add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact field.inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact field.mul_mem hx hy

/-- Restrict an ambient differential automorphism to the actual solution field. -/
def restrictAutomorphism (σ : E ≃ₐ[K] E) (hσ : ∀ x : E, (σ x)′ = σ x′) : Automorphism := by
  refine ⟨
    { toFun := fun x => ⟨σ x,ambient_automorphism_mem σ hσ x x.property⟩
      invFun := fun x => ⟨σ.symm x,ambient_automorphism_mem σ.symm
        (ambient_inverse_differential σ hσ) x x.property⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (σ.apply_symm_apply x)
      map_add' := fun x y => Subtype.ext (map_add σ (x : E) y)
      map_mul' := fun x y => Subtype.ext (map_mul σ (x : E) y)
      commutes' := fun a => Subtype.ext (σ.commutes a) },?_⟩
  intro x
  apply Subtype.ext
  exact hσ x

/-- The actual origin logarithm translation acts on the generated extension. -/
def originTurn : Automorphism :=
  restrictAutomorphism FifthComplex.turn FifthComplex.turn_derivative

private theorem ambient_turn_next (i : Fin 2) (v : QuarticComplex.Module) :
    FifthComplex.turn (functional i.castSucc v) =
      functional i.castSucc v+functional i.succ v := by
  have h := LinearMap.congr_fun (QuarticComplex.variation_next i) v
  change FifthComplex.turn (functional i.castSucc v)-functional i.castSucc v =
    functional i.succ v at h
  linear_combination h

private theorem ambient_turn_last (v : QuarticComplex.Module) :
    FifthComplex.turn (functional 2 v) = functional 2 v := by
  have h := LinearMap.congr_fun QuarticComplex.variation_last v
  change FifthComplex.turn (functional 2 v)-functional 2 v = 0 at h
  exact sub_eq_zero.mp h

theorem originTurn_next (i : Fin 2) (v : QuarticComplex.Module) :
    originTurn.val (basisFunctional i.castSucc v) =
      basisFunctional i.castSucc v+basisFunctional i.succ v :=
  Subtype.ext (ambient_turn_next i v)

theorem originTurn_last (v : QuarticComplex.Module) :
    originTurn.val (basisFunctional 2 v) = basisFunctional 2 v :=
  Subtype.ext (ambient_turn_last v)

def originMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1,0,0;1,1,0;0,1,1]

theorem actionMatrix_originTurn : actionMatrix originTurn = originMatrix := by
  ext i j
  have h := actionMatrix_unique originTurn j (fun r => originMatrix r j) (fun v => ?_)
  · exact congrFun h i
  fin_cases j
  · simpa [originMatrix,Fin.sum_univ_succ] using originTurn_next (0 : Fin 2) v
  · simpa [originMatrix,Fin.sum_univ_succ] using originTurn_next (1 : Fin 2) v
  · simpa [originMatrix,Fin.sum_univ_succ] using originTurn_last v

private def integerVariation : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0,0,0;1,0,0;0,1,0]

private def integerOrigin : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1,0,0;1,1,0;0,1,1]

private theorem integerOrigin_sub_one : integerOrigin-1 = integerVariation := by decide
private theorem integerVariation_three : integerVariation^3 = 0 := by decide
private theorem integerVariation_two_entry : (integerVariation^2) 2 0 = 1 := by decide

/-- The actual quartic Galois representation contains a regular unipotent
with nilpotency index exactly three. -/
theorem origin_variation_nilpotency :
    (actionMatrix originTurn-1)^3 = 0 ∧ (actionMatrix originTurn-1)^2 ≠ 0 := by
  rw [actionMatrix_originTurn]
  let ι : Matrix (Fin 3) (Fin 3) ℤ →+* Matrix (Fin 3) (Fin 3) ℂ :=
    (Int.castRingHom ℂ).mapMatrix
  have ho : ι integerOrigin = originMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ι,integerOrigin,originMatrix]
  have he : ι integerVariation = originMatrix-1 := by
    rw [← integerOrigin_sub_one,map_sub,map_one,ho]
  constructor
  · have h := congrArg ι integerVariation_three
    simpa only [map_pow,map_zero,he] using h
  · have h2 : ((originMatrix-1)^2 : Matrix (Fin 3) (Fin 3) ℂ) 2 0 = 1 := by
      rw [← he,← map_pow]
      change (Int.castRingHom ℂ) ((integerVariation^2) 2 0) = 1
      rw [integerVariation_two_entry,map_one]
    intro h
    rw [h] at h2
    exact zero_ne_one h2

end
end BinomialPowerSums.QuarticSolutionField
