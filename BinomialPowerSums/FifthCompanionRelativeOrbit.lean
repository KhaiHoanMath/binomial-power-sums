import BinomialPowerSums.PolynomialAffineBoxOrbit
import BinomialPowerSums.FifthCompanionFullGalois
import BinomialPowerSums.FifthCompanionTranscendenceBasis

/-!
# Twelve relative fifth-power derivative coordinates

Every supported augmented fifth automorphism gives an affine orbit of the
three canonical four-jet blocks. The seed block moves through nonzero
homogeneous vectors, while the two positive blocks have independent
translation vectors. A nonzero constant box detects polynomial relations.
-/

namespace BinomialPowerSums.FifthCompanionRelativeOrbit

open RelativePeriodAlgebra FifthComplex FifthConifoldCoordinates
open FifthCompanionField FifthCompanionGalois
open scoped RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] FifthSolutionField.baseAlgebra
attribute [local instance] FifthSolutionField.constantAlgebra FifthSolutionField.constantTower
attribute [local instance] FifthCompanionField.baseAlgebra
attribute [local instance] FifthCompanionField.constantAlgebra FifthCompanionField.constantTower
attribute [local instance] homogeneousAlgebra homogeneousTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 30000

local notation "B" => FifthSolutionField.Extension
local notation "F" => FifthCompanionField.Extension

variable {Q S : Type*} [Field Q] [Field S] [Algebra K S] [Algebra ℂ S]
  [IsScalarTower ℂ K S] [Algebra Q S]

local instance : CharZero S :=
  charZero_of_injective_algebraMap (algebraMap ℂ S).injective

/-- A full supported affine action makes all twelve canonical fifth jets
independent over the fixed field, with no relative independence premise. -/
theorem twelve_independent
    (f : F →ₐ[K] S)
    (hfull : ∀ σ : FifthCompanionGalois.Automorphism,
      ∃ τ : S ≃ₐ[Q] S, ∀ x, τ (f x) = f (σ.val x)) :
    AlgebraicIndependent Q (fun p : Fin 3 × Fin 4 => f (FifthCompanionJets.allTuple p)) := by
  let g : B →ₐ[K] S := f.comp homogeneousEmbedding
  let Y : Matrix (Fin 4) (Fin 4) S := FifthSolutionField.fundamentalMatrix.map g
  have hYunit : IsUnit Y :=
    (FifthSolutionField.fundamentalMatrix.isUnit_iff_isUnit_det.mpr
      (isUnit_iff_ne_zero.mpr FifthSolutionField.fundamentalMatrix_determinant_ne_zero)).map
      g.mapMatrix
  have hY : Function.Surjective Y.mulVecLin :=
    Matrix.mulVec_surjective_iff_isUnit.mpr hYunit
  have hgC (c : ℂ) : g (algebraMap ℂ B c) = algebraMap ℂ S c := by
    rw [IsScalarTower.algebraMap_apply ℂ K B,IsScalarTower.algebraMap_apply ℂ K S]
    exact g.commutes (algebraMap ℂ K c)
  let a : Fin 3 → S := Fin.cases (1/6) (fun _ => 1)
  have ha (j : Fin 3) : a j ≠ 0 := by
    cases j using Fin.cases with
    | zero => change (1/6 : S) ≠ 0; norm_num
    | succ j => exact one_ne_zero
  let T : ((Fin 3 × Fin 4) → S) →ₗ[S] ((Fin 3 × Fin 4) → S) :=
    { toFun := fun x p => ∑ r : Fin 4, (a p.1 * Y p.2 r) * x (p.1,r)
      map_add' := by
        intro x y
        funext p
        simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        funext p
        simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
        apply Finset.sum_congr rfl
        intro r _
        ring }
  have hTi (x : (Fin 3 × Fin 4) → S) (p : Fin 3 × Fin 4) :
      T x p = a p.1 * Y.mulVecLin (fun r => x (p.1,r)) p.2 := by
    change (∑ r, (a p.1 * Y p.2 r) * x (p.1,r)) =
      a p.1 * ∑ r, Y p.2 r * x (p.1,r)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    exact mul_assoc _ _ _
  have hT : Function.Surjective T := by
    intro x
    have hex (j : Fin 3) : ∃ y : Fin 4 → S,
        Y.mulVecLin y = fun i => (a j)⁻¹*x (j,i) := hY _
    choose y hy using hex
    refine ⟨fun p => y p.1 p.2,?_⟩
    funext p
    rw [hTi,hy]
    exact mul_inv_cancel_left₀ (ha p.1) (x p)
  let b : (Fin 3 × Fin 4) → S := fun p =>
    Fin.cases 0 (fun j => f (companionFunctional j (Pi.single p.2 1))) p.1
  apply PolynomialOrbit.independent_of_affine_constant_box_orbit (C := ℂ) T hT b
  intro c hc
  have hc0 : (fun r : Fin 4 => c (0,r)) ≠ 0 := by
    intro hz
    exact hc (0,0) (congrFun hz 0)
  obtain ⟨ρ,hρ⟩ := FifthSolutionField.fullColumnOrbit 3 (fun r => c (0,r)) hc0
  let d : TranslationVector := fun j r => c (j.succ,r)
  obtain ⟨σ,⟨hres,hdisp⟩,_⟩ := exists_unique_coordinates ρ d
  have hrestrict (x : B) : σ.val (homogeneousEmbedding x) =
      homogeneousEmbedding (ρ.val x) := by
    have h := restriction_apply σ x
    rw [hres] at h
    exact h.symm
  obtain ⟨τ,he⟩ := hfull σ
  refine ⟨τ,?_⟩
  funext p
  rcases p with ⟨j,i⟩
  rw [Pi.add_apply,hTi]
  cases j using Fin.cases with
  | zero =>
    change τ (f (homogeneousEmbedding
      (algebraMap K B (1/6)*FifthSolutionField.basisFunctional 3 (Pi.single i 1)))) =
      0+(1/6 : S)*Y.mulVecLin (fun r => algebraMap ℂ S (c (0,r))) i
    rw [he,hrestrict,zero_add]
    change g (ρ.val (algebraMap K B (1/6)*
      FifthSolutionField.basisFunctional 3 (Pi.single i 1))) = _
    rw [map_mul,ρ.val.commutes,FifthSolutionField.action_formula,map_mul,g.commutes,map_sum]
    simp only [map_div₀,map_one,map_ofNat]
    congr 1
    change (∑ r, g (algebraMap ℂ B (FifthSolutionField.actionMatrix ρ r 3)*
      FifthSolutionField.basisFunctional r (Pi.single i 1))) =
      ∑ r, g (FifthSolutionField.fundamentalMatrix i r)*algebraMap ℂ S (c (0,r))
    apply Finset.sum_congr rfl
    intro r _
    rw [map_mul,hgC,hρ]
    exact mul_comm _ _
  | succ j =>
    change τ (f (companionFunctional j (Pi.single i 1))) =
      f (companionFunctional j (Pi.single i 1))+
        1*Y.mulVecLin (fun r => algebraMap ℂ S (c (j.succ,r))) i
    rw [he,displacement_spec,hdisp,map_add,one_mul]
    congr 1
    change g (originSystem (d j) (Pi.single i 1)) =
      ∑ r, g (FifthSolutionField.fundamentalMatrix i r)*algebraMap ℂ S (c (j.succ,r))
    change g (∑ r, algebraMap ℂ B (d j r)*
      FifthSolutionField.basisFunctional r (Pi.single i 1)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [map_mul,hgC]
    exact mul_comm _ _

end
end BinomialPowerSums.FifthCompanionRelativeOrbit
