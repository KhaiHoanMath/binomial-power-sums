import BinomialPowerSums.SeedGaloisInterpolationField

/-!
# All parameters of a square-zero Galois variation

In the generated field, if a matrix 1 + N occurs and N² = 0, then
every 1 + tN occurs. We interpolate the automorphism on the algebra
of horizontal values. No algebraic-group closure hypothesis is needed.
-/

namespace BinomialPowerSums.SeedGalois.Frame

open PeriodSubquotient DifferentialMatrix
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open FifthComplex (K)

variable {n : ℕ} {F : Type} [Field F] [Algebra K F] [Algebra ℂ F]
    [Differential F] [IsScalarTower ℂ K F] (B : Frame n F)

def combination (j : Fin n) (v : Fin n → K) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] F where
  toFun M := ∑ i, M i j • B.u i v
  map_add' M N := by simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c M := by simp only [Matrix.smul_apply,smul_eq_mul,mul_smul,
    Finset.smul_sum,RingHom.id_apply]

omit [IsScalarTower ℂ K F] in
theorem combination_one (j : Fin n) (v : Fin n → K) :
    B.combination j v 1 = B.u j v := by
  simp [combination,Matrix.one_apply,ite_smul]

omit [IsScalarTower ℂ K F] in
theorem combination_action (σ : automorphisms F) (j : Fin n) (v : Fin n → K) :
    B.combination j v (B.actionMatrix σ) = σ.val (B.u j v) := by
  rw [B.action_formula]
  simp only [combination,LinearMap.coe_mk,AddHom.coe_mk,Algebra.smul_def]

def generators : Set F := Set.range fun p : Fin n × (Fin n → K) => B.u p.1 p.2

theorem variation_affine (σ : automorphisms F) (h : (B.actionMatrix σ - 1)^2 = 0) :
    Interpolation.Affine σ.val B.generators where
  step := by
    rintro _ ⟨⟨j,v⟩,rfl⟩
    have he : B.actionMatrix (σ*σ) - B.actionMatrix σ = B.actionMatrix σ - 1 := by
      rw [B.actionMatrix_mul]
      rw [pow_two,sub_mul,mul_sub,one_mul,mul_one] at h
      exact sub_eq_zero.mp h
    have hv := congrArg (B.combination j v) he
    simp only [map_sub,B.combination_action,B.combination_one] at hv
    rw [map_sub]
    exact hv
  stable := by
    rintro _ ⟨⟨j,v⟩,rfl⟩
    change σ.val (B.u j v) ∈ _
    rw [B.action_formula]
    apply Subalgebra.sum_mem
    intro i _
    rw [IsScalarTower.algebraMap_apply ℂ K F]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin ⟨(i,v),rfl⟩)

variable [DifferentialAlgebra K F]

theorem unipotent_line (hgen : B.field = ⊤)
    (σ : automorphisms F) (h : (B.actionMatrix σ - 1)^2 = 0) (t : ℂ) :
    ∃ τ : automorphisms F, B.actionMatrix τ = 1 + t • (B.actionMatrix σ - 1) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  have hd : ∀ x ∈ B.generators, x′ ∈ B.generators := by
    rintro _ ⟨⟨i,v⟩,rfl⟩
    exact ⟨(i,B.D.deriv v),(B.horizontal i v).symm⟩
  have ht : (algebraMap ℂ K t)′ = 0 := by
    rw [RatFunc.algebraMap_eq_C,← RatFunc.algebraMap_C,FifthComplex.parameter_polynomial,
      Polynomial.derivative_C,map_zero]
  obtain ⟨τ,hτ,hv⟩ := (B.variation_affine σ h).extend hgen hd σ.prop _ ht
  let M := 1 + t • (B.actionMatrix σ - 1)
  refine ⟨⟨τ,hτ⟩,?_⟩
  ext i j
  refine congrFun (B.actionMatrix_unique ⟨τ,hτ⟩ j (fun i => M i j) ?_) i
  intro v
  have he : B.combination j v M = τ (B.u j v) := by
    rw [hv _ ⟨(j,v),rfl⟩,← IsScalarTower.algebraMap_apply ℂ K F]
    simp only [M,map_add,map_smul,map_sub,B.combination_one,B.combination_action]
    rw [Algebra.smul_def]
  simpa only [combination,LinearMap.coe_mk,AddHom.coe_mk,Algebra.smul_def] using he.symm

end
end BinomialPowerSums.SeedGalois.Frame
