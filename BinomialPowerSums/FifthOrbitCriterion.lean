import BinomialPowerSums.FifthSolutionAutomorphisms
import BinomialPowerSums.PolynomialOrbitIndependence
import BinomialPowerSums.SymplecticVectorOrbit

/-!
# From the actual fifth-power automorphism orbit to four seed jets

The final algebraic-independence step is proved for the actual generated
solution field. A full nonzero orbit of its seed column suffices. The
symplectic-fullness formulation is also proved, using explicit symplectic
transvections and the nondegenerate Gram matrix already constructed.

The fullness hypotheses are not asserted here. Establishing them remains
the global differential Galois-group problem.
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
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 2000

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

/-- The actual differential automorphism group covers every nonzero
constant vector in the orbit of a specified fundamental column. -/
def FullColumnOrbit (j : Fin 4) : Prop :=
  ∀ c : Fin 4 → ℂ, c ≠ 0 → ∃ σ : Automorphism,
    ∀ i, actionMatrix σ i j = c i

/-- Fullness of the actual representation in the isometries of its
certified nondegenerate alternating Gram form. -/
def FullSymplecticImage : Prop :=
  ∀ e : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ),
    (∀ a b, FifthSymplectic.Solutions.complexGram.toBilin' (e a) (e b) =
      FifthSymplectic.Solutions.complexGram.toBilin' a b) →
    ∃ σ : Automorphism, ∀ i j, actionMatrix σ i j = e (Pi.single j 1) i

/-- Explicit symplectic transitivity supplies each fundamental-column orbit. -/
theorem fullColumnOrbit_of_fullSymplecticImage (h : FullSymplecticImage) (j : Fin 4) :
    FullColumnOrbit j := by
  intro c hc
  have hj : (Pi.single j (1 : ℂ) : Fin 4 → ℂ) ≠ 0 := by
    intro hz
    have hh := congrFun hz j
    simp at hh
  obtain ⟨e,he,hej⟩ := SymplecticVectorOrbit.exists_isometry_sending
    FifthSymplectic.Solutions.complexGram.toBilin'
    FifthSymplectic.Solutions.complexGram_alternating
    FifthSymplectic.Solutions.complexGram_nondegenerate (Pi.single j 1) c hj hc
  obtain ⟨σ,hσ⟩ := h e he
  exact ⟨σ,fun i => (hσ i j).trans (congrFun hej i)⟩

/-- A full column orbit proves independence of that column, even after
any nonzero scaling from the original rational-function field. -/
theorem scaled_column_independent_of_fullOrbit (j : Fin 4) (h : FullColumnOrbit j)
    (a : K) (ha : a ≠ 0) :
    AlgebraicIndependent K
      (fun i : Fin 4 => algebraMap K Extension a * fundamentalMatrix i j) := by
  let a' : Extension := algebraMap K Extension a
  have ha' : a' ≠ 0 := (map_ne_zero_iff _ (algebraMap K Extension).injective).mpr ha
  have hY : Function.Surjective fundamentalMatrix.mulVecLin :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      (fundamentalMatrix.isUnit_iff_isUnit_det.mpr
        (isUnit_iff_ne_zero.mpr fundamentalMatrix_determinant_ne_zero))
  let M : Matrix (Fin 4) (Fin 4) Extension := fun i r => a' * fundamentalMatrix i r
  let T := M.mulVecLin
  have hTi (y : Fin 4 → Extension) (i : Fin 4) :
      T y i = a' * fundamentalMatrix.mulVecLin y i := by
    change (∑ r, (a' * fundamentalMatrix i r) * y r) =
      a' * (∑ r, fundamentalMatrix i r * y r)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    exact mul_assoc _ _ _
  have hT : Function.Surjective T := by
    intro x
    obtain ⟨y,hy⟩ := hY (fun i => a'⁻¹ * x i)
    refine ⟨y,?_⟩
    funext i
    rw [hTi,hy]
    exact mul_inv_cancel_left₀ ha' (x i)
  apply PolynomialOrbit.independent_of_constant_orbit (C := ℂ) T hT
  intro c hc
  obtain ⟨σ,hσ⟩ := h c hc
  refine ⟨σ.val,?_⟩
  funext i
  change σ.val (algebraMap K Extension a * basisFunctional j (Pi.single i 1)) = _
  rw [map_mul,σ.val.commutes,action_formula]
  rw [hTi]
  change a' * (∑ r, algebraMap ℂ Extension (actionMatrix σ r j) *
    basisFunctional r (Pi.single i 1)) =
    a' * (∑ r, fundamentalMatrix i r * algebraMap ℂ Extension (c r))
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [hσ]
  exact mul_comm _ _

theorem column_independent_of_fullOrbit (j : Fin 4) (h : FullColumnOrbit j) :
    AlgebraicIndependent K (fun i : Fin 4 => fundamentalMatrix i j) := by
  simpa only [map_one,one_mul] using
    scaled_column_independent_of_fullOrbit j h 1 one_ne_zero

/-- The last fundamental column is exactly six times the actual seed jet. -/
theorem seed_column_value (i : Fin 4) :
    (fundamentalMatrix i 3 : E) = 6 * QuarticJet.Frobenius.coefficient (complexJet i.val) := by
  change topFunctional (Pi.single i 1) = _
  rw [topFunctional_value]
  congr 1
  congr 1
  change (∑ x : Fin 4, algebraMap K L (Pi.single i 1 x) * complexJet x.val) =
    complexJet i.val
  simp [Pi.single_apply]

/-- A full actual seed-column orbit implies joint algebraic independence
of all four actual fifth-power seed jets over ℂ(z). -/
theorem four_seed_jets_of_fullOrbit (h : FullColumnOrbit 3) :
    AlgebraicIndependent K (fun i : Fin 4 => complexJet i.val) := by
  have hu := scaled_column_independent_of_fullOrbit 3 h (1/6 : K) (by norm_num)
  have hi := hu.map' (f := field.val) field.val.injective
  have he (i : Fin 4) :
      field.val (algebraMap K Extension (1/6 : K) * fundamentalMatrix i 3) =
        QuarticJet.Frobenius.coefficient (complexJet i.val) := by
    rw [map_mul]
    change (algebraMap K E (1/6 : K)) * (fundamentalMatrix i 3 : E) = _
    rw [seed_column_value]
    norm_num [map_ofNat,← mul_assoc]
  simp only [Function.comp_def,he] at hi
  exact AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom K L E) hi

/-- The full symplectic-image assertion suffices for the actual four-jet
result; the orbit and polynomial-density deductions are discharged. -/
theorem four_seed_jets_of_fullSymplecticImage (h : FullSymplecticImage) :
    AlgebraicIndependent K (fun i : Fin 4 => complexJet i.val) :=
  four_seed_jets_of_fullOrbit (fullColumnOrbit_of_fullSymplecticImage h 3)

end
end BinomialPowerSums.FifthSolutionField
