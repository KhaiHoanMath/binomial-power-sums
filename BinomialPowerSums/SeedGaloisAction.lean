import BinomialPowerSums.SeedGaloisFrame

/-!
# The action on a full horizontal basis

All differential automorphisms fixing the parameter field act by constant
matrices. When the solutions generate the field, this action is faithful.
-/

namespace BinomialPowerSums.SeedGalois

open PeriodSubquotient DifferentialMatrix
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "K" => RatFunc ℂ

variable (E : Type) [Field E] [Algebra K E] [Differential E]

/-- The group of differential automorphisms over the parameter field. -/
def automorphisms : Subgroup (E ≃ₐ[K] E) where
  carrier := {σ | ∀ x : E, (σ x)′ = σ x′}
  one_mem' := by intro x; rfl
  mul_mem' := by
    intro σ τ hσ hτ x
    change (σ (τ x))′ = σ (τ x′)
    rw [hσ,hτ]
  inv_mem' := by
    intro σ hσ x
    have h := congrArg σ.symm (hσ (σ.symm x))
    simpa only [AlgEquiv.aut_inv,AlgEquiv.apply_symm_apply,AlgEquiv.symm_apply_apply] using h.symm

namespace Frame

variable {E} [Algebra ℂ E] [IsScalarTower ℂ K E] {n : ℕ} (B : Frame n E)

theorem automorphism_constant (σ : automorphisms E) (c : ℂ) :
    σ.val (algebraMap ℂ E c) = algebraMap ℂ E c :=
  by rw [IsScalarTower.algebraMap_apply ℂ K E,σ.val.commutes]

section
omit [IsScalarTower ℂ K E]

def actedFunctional (σ : automorphisms E) (i : Fin n) :
    (Fin n → K) →ₗ[K] E :=
  σ.val.toLinearMap.comp (B.u i)

theorem actedFunctional_solution (σ : automorphisms E) (i : Fin n) :
    B.D.IsSolution (B.actedFunctional σ i) := by
  intro v
  change (σ.val (B.u i v))′ =
    σ.val (B.u i (B.D.deriv v))
  rw [σ.property,B.horizontal i]

theorem exists_coordinates (σ : automorphisms E) (j : Fin n) :
    ∃ a : Fin n → ℂ, ∀ v : (Fin n → K),
      σ.val (B.u j v) =
        ∑ i, algebraMap ℂ E (a i)*B.u i v :=
  Connection.constant_coordinates B.D B.u B.horizontal
    B.independent B.span (fun a ha => (B.constants a).mp ha)
    (B.actedFunctional σ j) (B.actedFunctional_solution σ j)

/-- Column `j` contains the constant coordinates of the image of solution `j`. -/
def actionMatrix (σ : automorphisms E) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => Classical.choose (B.exists_coordinates σ j) i

theorem action_formula (σ : automorphisms E) (j : Fin n) (v : (Fin n → K)) :
    σ.val (B.u j v) =
      ∑ i, algebraMap ℂ E (B.actionMatrix σ i j)*B.u i v :=
  Classical.choose_spec (B.exists_coordinates σ j) v

private theorem coordinates_unique (a b : Fin n → ℂ)
    (he : ∀ v : (Fin n → K),
      (∑ i, algebraMap ℂ E (a i)*B.u i v) =
        ∑ i, algebraMap ℂ E (b i)*B.u i v) : a = b := by
  have hsum : Fintype.linearCombination E B.u
      (fun i => algebraMap ℂ E (a i)) =
      Fintype.linearCombination E B.u
        (fun i => algebraMap ℂ E (b i)) := by
    apply LinearMap.ext
    intro v
    simpa only [Fintype.linearCombination_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul] using he v
  have hab : (fun i => algebraMap ℂ E (a i)) =
      (fun i => algebraMap ℂ E (b i)) :=
    B.independent.fintypeLinearCombination_injective hsum
  funext i
  exact (algebraMap ℂ E).injective (congrFun hab i)

theorem actionMatrix_unique (σ : automorphisms E) (j : Fin n) (a : Fin n → ℂ)
    (ha : ∀ v : (Fin n → K), σ.val (B.u j v) =
      ∑ i, algebraMap ℂ E (a i)*B.u i v) :
    (fun i => B.actionMatrix σ i j) = a :=
  B.coordinates_unique _ _ (fun v => (B.action_formula σ j v).symm.trans (ha v))

@[simp] theorem actionMatrix_one : B.actionMatrix 1 = 1 := by
  ext i j
  have h := B.actionMatrix_unique 1 j (fun k => (1 : Matrix (Fin n) (Fin n) ℂ) k j)
    (fun v => by simp [Matrix.one_apply])
  exact congrFun h i

end

theorem actionMatrix_mul (σ τ : automorphisms E) :
    B.actionMatrix (σ*τ) = B.actionMatrix σ*B.actionMatrix τ := by
  ext i j
  have h := B.actionMatrix_unique (σ*τ) j
    (fun k => (B.actionMatrix σ*B.actionMatrix τ) k j) (fun v => ?_)
  · exact congrFun h i
  change σ.val (τ.val (B.u j v)) = _
  rw [B.action_formula]
  simp only [map_sum,map_mul,automorphism_constant,B.action_formula,Matrix.mul_apply,
    Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem actionMatrix_mul_inverse (σ : automorphisms E) :
    B.actionMatrix σ*B.actionMatrix σ⁻¹ = 1 := by
  rw [← B.actionMatrix_mul,mul_inv_cancel,B.actionMatrix_one]

theorem actionMatrix_inverse_mul (σ : automorphisms E) :
    B.actionMatrix σ⁻¹*B.actionMatrix σ = 1 := by
  rw [← B.actionMatrix_mul,inv_mul_cancel,B.actionMatrix_one]

def representation : automorphisms E →* (Matrix (Fin n) (Fin n) ℂ)ˣ where
  toFun σ :=
    { val := B.actionMatrix σ
      inv := B.actionMatrix σ⁻¹
      val_inv := B.actionMatrix_mul_inverse σ
      inv_val := B.actionMatrix_inverse_mul σ }
  map_one' := Units.ext B.actionMatrix_one
  map_mul' σ τ := Units.ext (B.actionMatrix_mul σ τ)

/-- The representation on a generated field is faithful. -/
theorem faithful (hgen : B.field = ⊤) : Function.Injective B.representation := by
  intro σ τ h
  have he : B.actionMatrix σ = B.actionMatrix τ := congrArg Units.val h
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  have hx : x ∈ B.field := by rw [hgen]; trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i,v⟩,rfl⟩ := hx
    change σ.val (B.u i v) = τ.val (B.u i v)
    rw [B.action_formula,B.action_formula,he]
  | algebraMap a => rw [σ.val.commutes,τ.val.commutes]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy]
  | inv x _ hx => rw [map_inv₀,map_inv₀,hx]

end Frame
end
end BinomialPowerSums.SeedGalois
