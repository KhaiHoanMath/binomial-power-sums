import BinomialPowerSums.PolynomialOrbitIndependence
import BinomialPowerSums.JetPrimitiveDescent

/-!
# All inhomogeneous columns over the homogeneous solution field

The homogeneous fundamental matrix carries the independent primitive
coordinates back to the prescribed derivatives. The row systems may
be chosen independently in each companion.
-/

namespace BinomialPowerSums.SeedGalois

open PeriodSubquotient
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 9000

variable {n r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}
  {h : Fin r → ℕ} {χ : Fin r → ℂ}
local notation "V" => Fin n → ℂ
local notation "W" => Fin n → K
local notation "A" => B.Extension


variable {I : Type} [Fintype I]

section Linear

open MvPolynomial

variable {R S : Type} [Field R] [Field S] [Algebra R S] [Infinite R]

omit [Fintype I] in
theorem independent_in_blocks (Y : I → Matrix (Fin n) (Fin n) R)
    (hY : ∀ j, IsUnit (Y j)) (x y : I × Fin n → S)
    (he : ∀ j i, x (j,i) = ∑ k, y (j,k) * algebraMap R S (Y j i k))
    (hy : AlgebraicIndependent R y) : AlgebraicIndependent R x := by
  let T (p : I × Fin n) : MvPolynomial (I × Fin n) R :=
    ∑ k, X (p.1,k) * C (Y p.1 p.2 k)
  have ha : (aeval y).comp (aeval T) = aeval x := by
    ext p
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    simp only [T,map_sum,map_mul,aeval_X,aeval_C]
    exact (he _ _).symm
  apply algebraicIndependent_iff.mpr
  intro P hP
  rw [← ha,AlgHom.comp_apply] at hP
  have hz := (algebraicIndependent_iff.mp hy) _ hP
  apply MvPolynomial.funext
  intro v
  choose a ha using fun j =>
    Matrix.mulVec_surjective_iff_isUnit.mpr (hY j) (fun i => v (j,i))
  let w (p : I × Fin n) := a p.1 p.2
  have hv : (aeval w).comp (aeval T) = aeval v := by
    ext p
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    simp only [T,map_sum,map_mul,aeval_X,aeval_C,Algebra.algebraMap_self_apply]
    rw [← show (Y p.1).mulVec (a p.1) p.2 = v p from congrFun (ha p.1) p.2]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [map_zero,← MvPolynomial.aeval_eq_eval,← hv,AlgHom.comp_apply,hz,map_zero]

end Linear

theorem GaloisProperties.affine_independent_rows (hg : GaloisProperties B h χ)
    (hv : RankOneVariation B.image) (f : I → (Fin n → K) →ₗ[K] E)
    (hrat : ∀ j v, ∃ k : K, (f j v)′ - f j (B.D.deriv v) = algebraMap K E k)
    (hsep : ∀ c : I → ℂ, (∀ v, (∑ j, c j • f j v) ∈ B.field) → c = 0)
    (w : I → Fin n → Fin n → K) (hw : ∀ j, Submodule.span K (Set.range (w j)) = ⊤) :
    AlgebraicIndependent A (fun p : I × Fin n => f p.1 (w p.1 p.2)) := by
  obtain ⟨y,hy,hi⟩ := hg.affine_expansion hv f hrat hsep
  let Y (j : I) : Matrix (Fin n) (Fin n) A := fun i k => B.closed.u k (w j i)
  let : Infinite A := Infinite.of_injective (algebraMap ℂ A) (algebraMap ℂ A).injective
  refine independent_in_blocks Y (fun j => ?_) _ (fun p => y p.1 p.2) (fun j i => (hy j (w j i)).symm) hi
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b hab
  apply B.closed.independent.fintypeLinearCombination_injective
  apply LinearMap.ext_on (hw j)
  rintro _ ⟨i,rfl⟩
  simpa only [Fintype.linearCombination_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Matrix.mulVec,dotProduct,Y,mul_comm] using congrFun hab i

theorem GaloisProperties.affine_independent (hg : GaloisProperties B h χ)
    (hv : RankOneVariation B.image) (f : I → (Fin n → K) →ₗ[K] E)
    (hrat : ∀ j v, ∃ k : K, (f j v)′ - f j (B.D.deriv v) = algebraMap K E k)
    (hsep : ∀ c : I → ℂ, (∀ v, (∑ j, c j • f j v) ∈ B.field) → c = 0) :
    AlgebraicIndependent A (fun p : I × Fin n => f p.1 (Pi.single p.2 1)) := by
  apply hg.affine_independent_rows hv f hrat hsep (fun _ i => Pi.single i 1)
  intro _
  simpa only [show (fun i => (Pi.single i 1 : W)) = (Pi.basisFun K (Fin n) : Fin n → W) by
    funext i; simp] using (Pi.basisFun K (Fin n)).span_eq

end
end BinomialPowerSums.SeedGalois
