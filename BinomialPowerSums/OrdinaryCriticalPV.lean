import BinomialPowerSums.SeedBlocksConstants
import BinomialPowerSums.SeedGaloisFrame
import BinomialPowerSums.DifferentialFractionGeneration
import BinomialPowerSums.DifferentialGaloisFixedField
import BinomialPowerSums.DifferentialSolutionRingSimple

/-!
# Picard–Vessiot fields after extension of the differential base

We work over the complex constant field. Given
a fundamental system over one differential extension, we construct
a Picard–Vessiot extension after an arbitrary further change of base
with the same constants. The two extensions need no common overfield.
-/

namespace BinomialPowerSums.DifferentialMatrix

open scoped Differential TensorProduct
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] DifferentialTensorProduct.differential
  DifferentialTensorProduct.left_differentialAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {K F : Type} [Field K] [Field F]
  [Algebra ℂ F] [CharZero F] [Differential F]

def PVExists (C : Type) [Field C] [Algebra C F] (A : Matrix ι ι F) : Prop :=
  ∃ (U : Type) (_ : Field U) (_ : Algebra F U) (_ : Algebra C U)
    (_ : IsScalarTower C F U) (_ : Differential U) (_ : DifferentialAlgebra F U)
    (Y : (Matrix ι ι U)ˣ),
    derivative Y.val = A.map (algebraMap F U) * Y.val ∧
    IsFractionRing (solutionRing (K := F) Y) U ∧
    ∀ a : U, a′ = 0 ↔ ∃ c : C, a = algebraMap C U c

private theorem pv_of_simple {R : Type} [CommRing R] [Nontrivial R] [Algebra F R]
    [Differential R] [DifferentialAlgebra F R]
    (hc : ∀ a : F, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ F c)
    (A : Matrix ι ι F) (Y : (Matrix ι ι R)ˣ)
    (hY : derivative Y.val = A.map (algebraMap F R) * Y.val)
    (hgen : Algebra.adjoin F (Set.range (coordinates Y)) = ⊤)
    (hs : DifferentialIdeal.Simple R) : PVExists ℂ A := by
  have : IsDomain R := hs.domain (L:=F)
  have : Algebra.FiniteType F R := by
    rw [Algebra.FiniteType.iff_quotient_mvPolynomial]
    exact ⟨Set.finite_range (coordinates Y) |>.toFinset, MvPolynomial.aeval Subtype.val,
      by
        rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range]
        refine Eq.trans (congrArg (Algebra.adjoin F) ?_) hgen
        ext x
        simp⟩
  let U := FractionRing R
  let : Differential U := DifferentialFraction.differential
  have : DifferentialAlgebra R U := DifferentialFraction.differentialAlgebra
  let : Algebra ℂ R := ((algebraMap F R).comp (algebraMap ℂ F)).toAlgebra
  have : IsScalarTower ℂ F R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℂ F U := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply ℂ R U, IsScalarTower.algebraMap_apply ℂ F R,
      IsScalarTower.algebraMap_apply F R U]
  have : DifferentialAlgebra F U := by
    refine ⟨fun a => ?_⟩
    rw [IsScalarTower.algebraMap_apply F R U,deriv_algebraMap,deriv_algebraMap,
      IsScalarTower.algebraMap_apply F R U]
  refine ⟨U,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    mapUnit (algebraMap R U) Y,fraction_system_equation A Y hY,
    isFractionRing_generated_system Y hgen,fun a => ⟨hs.fraction_constants hc a,?_⟩⟩
  rintro ⟨c,rfl⟩
  rw [IsScalarTower.algebraMap_apply ℂ F U,deriv_algebraMap,(hc _).mpr ⟨_,rfl⟩,map_zero]

private theorem pv_of_system {R : Type} [CommRing R] [Nontrivial R] [Algebra F R]
    [Differential R] [DifferentialAlgebra F R]
    (hc : ∀ a : F, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ F c)
    (A : Matrix ι ι F) (Y : (Matrix ι ι R)ˣ)
    (hY : derivative Y.val = A.map (algebraMap F R) * Y.val) : PVExists ℂ A := by
  let S := solutionRing (K:=F) Y
  let := ringDifferential A Y hY
  have := ringDifferentialAlgebra A Y hY
  have := solutionRing_noetherian (K:=F) Y
  obtain ⟨I,hi,hne,hs⟩ := DifferentialIdeal.maximal_quotient (R:=S)
  let T := S ⧸ I
  let := DifferentialIdeal.quotientDifferential I hi
  have := DifferentialIdeal.quotientDifferentialAlgebra (K:=F) I hi
  have : Nontrivial T := Ideal.Quotient.nontrivial_iff.mpr hne
  let g : S →ₐ[F] T := Ideal.Quotient.mkₐ F I
  let Z := ringMatrix (K:=F) Y
  refine pv_of_simple hc A (mapUnit g.toRingHom Z) ?_ ?_ hs
  · rw [mapUnit_val,derivative_map g.toRingHom (DifferentialIdeal.quotient_derivative I hi),
      show derivative Z.val = _ from ringMatrix_equation A Y hY]
    change g.toRingHom.mapMatrix (_*_) = _
    rw [map_mul]
    congr 1
  · change solutionRing (K:=F) _ = ⊤
    rw [← image_solutionRing g, solutionRing, ringMatrix_generates, Algebra.map_top]
    rw [AlgHom.range_eq_top]
    exact Ideal.Quotient.mk_surjective

variable [Differential K] [Algebra K F] [DifferentialAlgebra K F]

/-- Existence after a change of base, in particular to a local Laurent field. -/
theorem pv_base_change {R : Type} [CommRing R] [Nontrivial R] [Algebra K R]
    [Differential R] [DifferentialAlgebra K R]
    (hc : ∀ a : F, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ F c)
    (A : Matrix ι ι K) (Y : (Matrix ι ι R)ˣ)
    (hY : derivative Y.val = A.map (algebraMap K R) * Y.val) :
    PVExists ℂ (A.map (algebraMap K F)) := by
  let g : R →ₐ[K] F ⊗[K] R := Algebra.TensorProduct.includeRight
  refine pv_of_system hc _ (mapUnit g.toRingHom Y) ?_
  rw [mapUnit_val,derivative_map g.toRingHom
    (fun _ => DifferentialTensorProduct.derivative_includeRight _),hY]
  change g.toRingHom.mapMatrix (_*_) = _
  rw [map_mul]
  congr 1
  ext i j
  exact (g.commutes _).trans (IsScalarTower.algebraMap_apply K F _ _)

end
end BinomialPowerSums.DifferentialMatrix
