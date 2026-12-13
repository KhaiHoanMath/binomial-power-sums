import BinomialPowerSums.FifthSolutionField

/-!
# Faithful constant matrices of actual fifth-power differential automorphisms

Automorphisms of the finitely generated solution field act on its complete
horizontal system by unique complex matrices. The action is faithful and
respects multiplication. These are automorphisms of the generated field,
not merely restrictions of automorphisms of the much larger Laurent field.
-/

namespace BinomialPowerSums.FifthSolutionField

open PeriodSubquotient DifferentialBound RelativePeriodAlgebra FifthComplex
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

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance : CharZero L :=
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

def actedFunctional (σ : Automorphism) (i : Fin 4) :
    FifthComplex.Module →ₗ[K] Extension :=
  σ.val.toLinearMap.comp (basisFunctional i)

theorem actedFunctional_solution (σ : Automorphism) (i : Fin 4) :
    connection.IsSolution (actedFunctional σ i) := by
  intro v
  change (σ.val (basisFunctional i v))′ =
    σ.val (basisFunctional i (connection.deriv v))
  rw [σ.property,basisFunctional_solution i]

theorem exists_coordinates (σ : Automorphism) (j : Fin 4) :
    ∃ a : Fin 4 → ℂ, ∀ v : FifthComplex.Module,
      σ.val (basisFunctional j v) =
        ∑ i, algebraMap ℂ Extension (a i)*basisFunctional i v :=
  Connection.constant_coordinates connection basisFunctional basisFunctional_solution
    basisFunctional_independent basisFunctional_span (fun a ha => (constants a).mp ha)
    (actedFunctional σ j) (actedFunctional_solution σ j)

/-- Column `j` contains the constant coordinates of the image of solution `j`. -/
def actionMatrix (σ : Automorphism) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => Classical.choose (exists_coordinates σ j) i

theorem action_formula (σ : Automorphism) (j : Fin 4) (v : FifthComplex.Module) :
    σ.val (basisFunctional j v) =
      ∑ i, algebraMap ℂ Extension (actionMatrix σ i j)*basisFunctional i v :=
  Classical.choose_spec (exists_coordinates σ j) v

private theorem coordinates_unique (a b : Fin 4 → ℂ)
    (he : ∀ v : FifthComplex.Module,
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

theorem actionMatrix_unique (σ : Automorphism) (j : Fin 4) (a : Fin 4 → ℂ)
    (ha : ∀ v : FifthComplex.Module, σ.val (basisFunctional j v) =
      ∑ i, algebraMap ℂ Extension (a i)*basisFunctional i v) :
    (fun i => actionMatrix σ i j) = a :=
  coordinates_unique _ _ (fun v => (action_formula σ j v).symm.trans (ha v))

@[simp] theorem actionMatrix_one : actionMatrix 1 = 1 := by
  ext i j
  have h := actionMatrix_unique 1 j (fun k => (1 : Matrix (Fin 4) (Fin 4) ℂ) k j)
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
group by invertible complex four-by-four matrices. -/
def representation : Automorphism →* (Matrix (Fin 4) (Fin 4) ℂ)ˣ where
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

/-- The rational concomitant evaluated inside the generated field. -/
def scalarPairing : LinearMap.BilinForm Extension (Fin 4 → Extension) :=
  FourthConcomitant.pairing
    (algebraMap K Extension (algebraMap QK K (FifthSymplectic.h RatFunc.X)))
    (algebraMap K Extension (algebraMap QK K (FifthSymplectic.first RatFunc.X)))
    (algebraMap K Extension (algebraMap QK K (FifthSymplectic.k RatFunc.X)))

def solutionRow (i : Fin 4) : Fin 4 → Extension :=
  fun j => basisFunctional i (Pi.single j 1)

theorem scalarPairing_inclusion (a b : Fin 4 → Extension) :
    (scalarPairing a b : E) =
      FifthSymplectic.extendedPairing E (fun i => (a i : E)) (fun i => (b i : E)) := by
  change field.val (scalarPairing a b) = _
  simp only [scalarPairing,FifthSymplectic.extendedPairing,FourthConcomitant.pairing_apply,
    map_add,map_sub,map_mul,AlgHom.commutes,
    ← IsScalarTower.algebraMap_apply QK K E]
  rfl

theorem solutionRow_inclusion (i : Fin 4) :
    (fun j => (solutionRow i j : E)) = FifthFrobenius.Fundamental.ordinaryMatrix.col i := by
  funext j
  exact functional_single i j

theorem constant_inclusion (c : ℂ) :
    ((algebraMap ℂ Extension c : Extension) : E) = algebraMap ℂ E c :=
  (complex_constant_tower c).symm

/-- On the certified solution basis the concomitant is the same
nondegenerate complex alternating Gram matrix as in the ambient field. -/
theorem scalarPairing_basis (i j : Fin 4) :
    scalarPairing (solutionRow i) (solutionRow j) =
      algebraMap ℂ Extension (FifthSymplectic.Solutions.complexGram i j) := by
  apply Subtype.ext
  rw [scalarPairing_inclusion,solutionRow_inclusion,solutionRow_inclusion,
    FifthSymplectic.Solutions.ordinary_column_jet,
    FifthSymplectic.Solutions.ordinary_column_jet,constant_inclusion]
  exact (FifthSymplectic.Solutions.complexGram_entry i j).symm

theorem scalarPairing_automorphism (σ : Automorphism) (a b : Fin 4 → Extension) :
    scalarPairing (fun i => σ.val (a i)) (fun i => σ.val (b i)) =
      σ.val (scalarPairing a b) := by
  simp only [scalarPairing,FourthConcomitant.pairing_apply,map_add,map_sub,map_mul,
    σ.val.commutes]

def solutionCombination (a : Fin 4 → ℂ) : Fin 4 → Extension :=
  Fintype.linearCombination Extension solutionRow (fun i => algebraMap ℂ Extension (a i))

theorem scalarPairing_combination (a b : Fin 4 → ℂ) :
    scalarPairing (solutionCombination a) (solutionCombination b) =
      algebraMap ℂ Extension (FifthSymplectic.Solutions.complexGram.toBilin' a b) := by
  simp only [solutionCombination,Fintype.linearCombination_apply,map_sum,LinearMap.sum_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul,scalarPairing_basis,
    Matrix.toBilin'_apply,Finset.mul_sum,map_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem action_solutionRow (σ : Automorphism) (j : Fin 4) :
    (fun i => σ.val (solutionRow j i)) =
      solutionCombination (fun i => actionMatrix σ i j) := by
  funext i
  simpa only [solutionCombination,solutionRow,Fintype.linearCombination_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul] using
    action_formula σ j (Pi.single i 1)

theorem actionMatrix_pair_columns (σ : Automorphism) (i j : Fin 4) :
    FifthSymplectic.Solutions.complexGram.toBilin'
      (fun a => actionMatrix σ a i) (fun a => actionMatrix σ a j) =
        FifthSymplectic.Solutions.complexGram i j := by
  apply (algebraMap ℂ Extension).injective
  rw [← scalarPairing_combination,← action_solutionRow,← action_solutionRow,
    scalarPairing_automorphism,scalarPairing_basis,automorphism_constant]

/-- Every differential automorphism of the actual generated solution field
has a complex symplectic matrix in the certified full origin basis. -/
theorem actionMatrix_symplectic (σ : Automorphism) :
    (actionMatrix σ).transpose * FifthSymplectic.Solutions.complexGram * actionMatrix σ =
      FifthSymplectic.Solutions.complexGram := by
  ext i j
  have h := actionMatrix_pair_columns σ i j
  simp only [Matrix.toBilin'_apply] at h
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact h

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
    let f : FifthComplex.Module →ₗ[K] E := σ.toLinearMap.comp (functional i)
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

private theorem ambient_turn_next (i : Fin 3) (v : FifthComplex.Module) :
    FifthComplex.turn (functional i.castSucc v) =
      functional i.castSucc v+functional i.succ v := by
  have hb (w : FifthComplex.RationalModule) :
      FifthComplex.turn (FifthFrobenius.Full.basisFunctionals i.castSucc w) =
        FifthFrobenius.Full.basisFunctionals i.castSucc w+
          FifthFrobenius.Full.basisFunctionals i.succ w := by
    have h := LinearMap.congr_fun (FifthFrobenius.Full.variation_next i) w
    change FifthComplex.turn (FifthFrobenius.Full.basisFunctionals i.castSucc w)-
      FifthFrobenius.Full.basisFunctionals i.castSucc w =
        FifthFrobenius.Full.basisFunctionals i.succ w at h
    linear_combination h
  change FifthComplex.turn (∑ j, algebraMap K E (v j)*
      FifthFrobenius.Full.basisFunctionals i.castSucc (rationalBasis j)) = _
  simp only [map_sum,map_mul,FifthComplex.turn.commutes,hb,mul_add,Finset.sum_add_distrib]
  rfl

private theorem ambient_turn_last (v : FifthComplex.Module) :
    FifthComplex.turn (functional 3 v) = functional 3 v := by
  have hb (w : FifthComplex.RationalModule) :
      FifthComplex.turn (FifthFrobenius.Full.basisFunctionals 3 w) =
        FifthFrobenius.Full.basisFunctionals 3 w := by
    have h := LinearMap.congr_fun FifthFrobenius.Full.variation_last w
    change FifthComplex.turn (FifthFrobenius.Full.basisFunctionals 3 w)-
      FifthFrobenius.Full.basisFunctionals 3 w = 0 at h
    exact sub_eq_zero.mp h
  change FifthComplex.turn (∑ j, algebraMap K E (v j)*
      FifthFrobenius.Full.basisFunctionals 3 (rationalBasis j)) = _
  simp only [map_sum,map_mul,FifthComplex.turn.commutes,hb]
  rfl

theorem originTurn_next (i : Fin 3) (v : FifthComplex.Module) :
    originTurn.val (basisFunctional i.castSucc v) =
      basisFunctional i.castSucc v+basisFunctional i.succ v :=
  Subtype.ext (ambient_turn_next i v)

theorem originTurn_last (v : FifthComplex.Module) :
    originTurn.val (basisFunctional 3 v) = basisFunctional 3 v :=
  Subtype.ext (ambient_turn_last v)

def originMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,0,0,0;1,1,0,0;0,1,1,0;0,0,1,1]

theorem actionMatrix_originTurn : actionMatrix originTurn = originMatrix := by
  ext i j
  have h := actionMatrix_unique originTurn j (fun r => originMatrix r j) (fun v => ?_)
  · exact congrFun h i
  fin_cases j
  · simpa [originMatrix,Fin.sum_univ_succ] using originTurn_next (0 : Fin 3) v
  · simpa [originMatrix,Fin.sum_univ_succ] using originTurn_next (1 : Fin 3) v
  · simpa [originMatrix,Fin.sum_univ_succ] using originTurn_next (2 : Fin 3) v
  · simpa [originMatrix,Fin.sum_univ_succ] using originTurn_last v

private def integerVariation : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0,0,0,0;1,0,0,0;0,1,0,0;0,0,1,0]

private def integerOrigin : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,0,0,0;1,1,0,0;0,1,1,0;0,0,1,1]

private theorem integerOrigin_sub_one : integerOrigin-1 = integerVariation := by decide

private theorem integerVariation_four : integerVariation^4 = 0 := by decide

private theorem integerVariation_three_entry : (integerVariation^3) 3 0 = 1 := by decide

/-- The actual automorphism representation contains a unipotent element
whose variation has nilpotency index exactly four. -/
theorem origin_variation_nilpotency :
    (actionMatrix originTurn-1)^4 = 0 ∧ (actionMatrix originTurn-1)^3 ≠ 0 := by
  rw [actionMatrix_originTurn]
  let ι : Matrix (Fin 4) (Fin 4) ℤ →+* Matrix (Fin 4) (Fin 4) ℂ :=
    (Int.castRingHom ℂ).mapMatrix
  have ho : ι integerOrigin = originMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ι,integerOrigin,originMatrix]
  have he : ι integerVariation = originMatrix-1 := by
    rw [← integerOrigin_sub_one,map_sub,map_one,ho]
  constructor
  · have h := congrArg ι integerVariation_four
    simpa only [map_pow,map_zero,he] using h
  · have h3 : ((originMatrix-1)^3 : Matrix (Fin 4) (Fin 4) ℂ) 3 0 = 1 := by
      rw [← he,← map_pow]
      change (Int.castRingHom ℂ) ((integerVariation^3) 3 0) = 1
      rw [integerVariation_three_entry,map_one]
    intro h
    rw [h] at h3
    exact zero_ne_one h3

end
end BinomialPowerSums.FifthSolutionField
