import BinomialPowerSums.FifthGaloisFixedField
import BinomialPowerSums.FifthGaloisIrreducibility
import BinomialPowerSums.FifthTransvectionOrbit

/-!
# The full differential Galois image and four independent fifth-power jets

The common fixed field of the actual differential automorphisms is ℂ(z).
Descent and the proved simplicity of the actual differential module
therefore give irreducibility of its constant representation. The full
conifold transvection group, the regular origin unipotent, and elementary
symplectic generation then identify the entire actual symplectic image.
The polynomial orbit criterion then proves joint algebraic independence
of all four seed jets.

Every input in this chain is a proved theorem about the actual solution
field. No full-image or representation-irreducibility premise remains.
-/

namespace BinomialPowerSums.FifthSolutionField

open FifthConifoldCoordinates FifthTransvectionOrbit
open scoped RatFunc
noncomputable section

/-- Irreducibility of the actual complex constant representation. -/
theorem representation_irreducible : FifthTransvectionOrbit.Irreducible :=
  irreducible_of_fixed_field fixed_element_mem_base

/-- The faithful actual differential Galois representation has full
image in the isometry group of its certified nondegenerate alternating form. -/
theorem fullSymplecticImage : FullSymplecticImage :=
  FifthTransvectionOrbit.fullSymplecticImage_of_irreducible representation_irreducible

/-- The symplectic group of the certified complex solution Gram form. -/
def symplecticGroup : Subgroup (Vector ≃ₗ[ℂ] Vector) where
  carrier := {e | ∀ x y, symplecticForm (e x) (e y) = symplecticForm x y}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro e f he hf x y
    change symplecticForm (e (f x)) (e (f y)) = symplecticForm x y
    rw [he,hf]
  inv_mem' := by
    intro e he x y
    have h := he (e⁻¹ x) (e⁻¹ y)
    simpa only [LinearEquiv.coe_inv,LinearEquiv.apply_symm_apply] using h.symm

/-- The actual differential Galois representation with its precise symplectic codomain. -/
def symplecticRepresentation : Automorphism →* symplecticGroup where
  toFun σ := ⟨actionEquiv σ,actionMatrix_preserves σ⟩
  map_one' := Subtype.ext actionHom.map_one
  map_mul' σ τ := Subtype.ext (actionHom.map_mul σ τ)

theorem symplecticRepresentation_bijective : Function.Bijective symplecticRepresentation := by
  constructor
  · intro σ τ h
    exact actionHom_injective (congrArg Subtype.val h)
  · intro e
    obtain ⟨σ,hσ⟩ := fullSymplecticImage e.val e.property
    refine ⟨σ,?_⟩
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply (Pi.basisFun ℂ (Fin 4)).ext
    intro j
    simp only [Pi.basisFun_apply]
    ext i
    change (actionMatrix σ).mulVec (Pi.single j 1) i = e.val (Pi.single j 1) i
    simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using hσ i j

/-- An actual group isomorphism identifies the differential Galois group
with the full symplectic group of its rank-four solution space. -/
def differentialGaloisEquiv : Automorphism ≃* symplecticGroup :=
  MulEquiv.ofBijective symplecticRepresentation symplecticRepresentation_bijective

/-- Every nonzero vector occurs in each actual fundamental-column orbit. -/
theorem fullColumnOrbit (j : Fin 4) : FullColumnOrbit j :=
  FifthTransvectionOrbit.fullColumnOrbit_of_irreducible representation_irreducible j

/-- The actual fifth-power seed and its first three derivatives are
jointly algebraically independent over the complex rational-function field. -/
theorem four_seed_jets :
    AlgebraicIndependent FifthComplex.K
      (fun i : Fin 4 => FifthComplex.complexJet i.val) :=
  FifthTransvectionOrbit.four_seed_jets_of_irreducible representation_irreducible

end
end BinomialPowerSums.FifthSolutionField
