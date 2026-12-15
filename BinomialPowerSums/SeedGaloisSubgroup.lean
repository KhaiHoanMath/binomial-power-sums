import BinomialPowerSums.SeedGaloisLargeBlock
import BinomialPowerSums.SeedJordanPowers
import BinomialPowerSums.SeedJordanForms

/-!
# Irreducibility under the unipotents of a seed Galois group

No assumption on the other singularities is needed when the block
of length r−1 at zero is longer than half the solution dimension.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan UnipotentOrbit
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}
  {h : Fin r → ℕ} {χ : Fin r → ℂ}

private def act : (Matrix (Fin n) (Fin n) ℂ)ˣ →* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) where
  toFun g :=
    { g.val.mulVecLin with
      invFun := (g⁻¹).val.mulVec
      left_inv := by
        intro x
        change (g⁻¹).val.mulVec (g.val.mulVec x) = x
        rw [Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec]
      right_inv := by
        intro x
        change g.val.mulVec ((g⁻¹).val.mulVec x) = x
        rw [Matrix.mulVec_mulVec,Units.mul_inv,Matrix.one_mulVec] }
  map_one' := by
    apply LinearEquiv.ext
    intro x
    exact Matrix.one_mulVec x
  map_mul' g k := by
    apply LinearEquiv.ext
    intro x
    exact (Matrix.mulVec_mulVec x g.val k.val).symm


def Frame.linearAction (C : Frame n E) :
    automorphisms E →* ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :=
  act.comp C.representation

def Frame.image (C : Frame n E) : Subgroup ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :=
  C.closed.linearAction.range

theorem GaloisProperties.group_irreducible (hb : GaloisProperties B h χ) :
    GroupIrreducible B.image :=
  fun W hw => hb.irreducible W fun σ => hw _ ⟨σ,rfl⟩

theorem GaloisProperties.unipotent_irreducible (hb : GaloisProperties B h χ)
    (hsize : n/2 ≤ r-2)
    (hs : ∀ A : Matrix (Fin n) (Fin n) ℂ, MatrixBlocks A h χ →
        (A^2-1)^(r-1) = 0 ∧ (A^2-1)^(r-2) ≠ 0) :
    UnipotentOrbit.Irreducible B.image := by
  obtain ⟨σ,hσ⟩ := hb.local_element
  obtain ⟨hz,hne⟩ := hs _ hσ
  let u := B.closed.linearAction (σ^2)
  have he : (u.toLinearMap - 1 : End ℂ (Fin n → ℂ)) =
      Matrix.toLinAlgEquiv' (B.closed.actionMatrix σ ^ 2 - 1) := by
    rw [map_sub,map_one]
    congr 1
    change Matrix.toLinAlgEquiv' (B.closed.actionMatrix (σ^2)) = _
    rw [pow_two,B.closed.actionMatrix_mul,pow_two]
  refine of_large_block _ hb.group_irreducible (u := u) ⟨σ^2,rfl⟩ ?_ ?_
  · exact ⟨r-1,by rw [he,← map_pow,hz,map_zero]⟩
  · rw [he,← map_pow,Module.finrank_pi,Fintype.card_fin]
    intro ht
    apply hne
    exact pow_eq_zero_of_le hsize (Matrix.toLinAlgEquiv'.injective (ht.trans (map_zero _).symm))

theorem GaloisProperties.ordinary_unipotents (hr : 2 ≤ r)
    (hb : GaloisProperties B (@ordinaryHeight r) (fun _ => 1))
    (hsize : n/2 ≤ r-2) : UnipotentOrbit.Irreducible B.image :=
  hb.unipotent_irreducible hsize fun _ h => h.ordinary_square_index hr

theorem GaloisProperties.alternating_unipotents (hr : 2 ≤ r)
    (hb : GaloisProperties B (@alternatingHeight r) (fun j => (-1:ℂ)^j.val))
    (hsize : n/2 ≤ r-2) : UnipotentOrbit.Irreducible B.image :=
  hb.unipotent_irreducible hsize fun _ h => h.alternating_square_index hr

end
end BinomialPowerSums.SeedGalois
