import BinomialPowerSums.DifferentialSolutionRing
import BinomialPowerSums.DifferentialFractionComparison

/-!
# Generated fundamental systems in a fraction-field model

Passing from a generated fundamental algebra to its fraction field
preserves the fraction-field hypothesis used by the differential
automorphism-extension theorem.  This supplies the structural bridge
needed when a joint solution field is represented as a fraction ring.
-/

namespace BinomialPowerSums.DifferentialMatrix

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false

variable {K R F n : Type*} [Field K] [CommRing R] [Field F]
  [Algebra K R] [Algebra K F] [Algebra R F] [IsScalarTower K R F]
  [IsFractionRing R F] [Fintype n] [DecidableEq n]

/-- If a unit matrix generates an algebra, its image generates a
subalgebra having the same fraction field as the original algebra. -/
theorem isFractionRing_generated_system (Y : (Matrix n n R)ˣ)
    (hgen : Algebra.adjoin K (Set.range (coordinates Y)) = ⊤) :
    IsFractionRing (solutionRing (K := K) (mapUnit (algebraMap R F) Y)) F := by
  let f : R →ₐ[K] F := IsScalarTower.toAlgHom K R F
  have himage : f.range = solutionRing (K := K) (mapUnit (algebraMap R F) Y) := by
    calc
      f.range = (⊤ : Subalgebra K R).map f := (Algebra.map_top f).symm
      _ = (solutionRing (K := K) Y).map f := by rw [solutionRing,hgen]
      _ = solutionRing (K := K) (mapUnit (algebraMap R F) Y) := image_solutionRing f Y
  have hm (a : R) : algebraMap R F a ∈
      solutionRing (K := K) (mapUnit (algebraMap R F) Y) :=
    himage ▸ f.mem_range_self a
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R x
  exact ⟨⟨algebraMap R F a,hm a⟩,⟨algebraMap R F b,hm b⟩,rfl⟩

variable [Differential R] [Differential F] [DifferentialAlgebra R F]

omit [IsFractionRing R F] in
/-- The mapped unit solves the same base differential system. -/
theorem fraction_system_equation (A : Matrix n n K) (Y : (Matrix n n R)ˣ)
    (hY : derivative (Y : Matrix n n R) = A.map (algebraMap K R)*Y) :
    derivative (mapUnit (algebraMap R F) Y : Matrix n n F) =
      A.map (algebraMap K F)*mapUnit (algebraMap R F) Y := by
  rw [mapUnit_val,derivative_map (algebraMap R F) (fun a => deriv_algebraMap a),hY]
  change (algebraMap R F).mapMatrix (_*_) = _
  rw [map_mul]
  congr 1
  ext i j
  exact (IsScalarTower.algebraMap_apply K R F (A i j)).symm

end
end BinomialPowerSums.DifferentialMatrix
