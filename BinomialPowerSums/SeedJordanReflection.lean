import BinomialPowerSums.SeedJordanSymplectic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Reflections in the even seed representations

A rank-one variation preserving a nonzero invariant form in even
exponent is a reflection. Its lift to the generated solution field
has order two and determinant minus one on the solution space.
-/

namespace BinomialPowerSums.SeedGalois

open TensorChains SeedJordan
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n r : ℕ}

/-- If the variation has image in a line, the determinant of the
operator equals its eigenvalue on that line. -/
theorem variation_det (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ)
    (hv : v ≠ 0) (hline : ∀ x, ∃ c : ℂ, A.mulVec x - x = c • v)
    (c : ℂ) (he : A.mulVec v = c • v) : A.det = c := by
  choose u hu using (fun i => hline (Pi.single i 1))
  have hm (x : Fin n → ℂ) : (Matrix.vecMulVec v u).mulVec x = (u ⬝ᵥ x) • v := by
    ext i
    simp only [Matrix.mulVec,dotProduct,Matrix.vecMulVec_apply,Pi.smul_apply,
      smul_eq_mul,mul_assoc,← Finset.mul_sum]
    rw [mul_comm]
  have ha : A = 1 + Matrix.vecMulVec v u := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [Matrix.add_mulVec,Matrix.one_mulVec,hm,dotProduct_single_one,add_comm,
      ← sub_eq_iff_eq_add,hu]
  rw [ha,Matrix.add_mulVec,Matrix.one_mulVec,hm] at he
  rw [ha,Matrix.vecMulVec_eq Unit,Matrix.det_one_add_replicateCol_mul_replicateRow]
  apply smul_left_injective ℂ hv
  dsimp only
  rw [add_smul,one_smul,he]

variable {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}
  {h : Fin r → ℕ} {χ : Fin r → ℂ} {F : LinearMap.BilinForm ℂ (Fin n → ℂ)}

theorem Frame.linearAction_injective (B : Frame n E) :
    Function.Injective B.closed.linearAction := by
  intro σ τ he
  apply B.closed.faithful B.closed_generates
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  exact DFunLike.congr_fun he (Pi.single i 1)

/-- An involution on the solution field inducing an orthogonal
reflection in the given invariant form. -/
def HasReflection (B : Frame n E) (F : LinearMap.BilinForm ℂ (Fin n → ℂ)) : Prop :=
  ∃ σ : automorphisms B.Extension, σ ≠ 1 ∧ σ^2 = 1 ∧ (B.closed.actionMatrix σ).det = -1 ∧
    ∃ v : Fin n → ℂ, F v v ≠ 0 ∧
      ∀ x, (B.closed.actionMatrix σ).mulVec x = x - (2 * F v x / F v v) • v

namespace GaloisProperties

theorem reflection (hb : GaloisProperties B h χ)
    (hf : Preserves B F) (hn : F ≠ 0) (hs : F.IsSymm)
    (hvar : RankOneVariation B.image) : HasReflection B F := by
  obtain ⟨g,hg,hne,hline⟩ := hvar
  obtain ⟨v,hv,hgv,he,hg2⟩ := SeedJordanVariation.symmetric F hs
    (hb.nondegenerate hf hn) g (hf.image g hg) hne hline
  obtain ⟨σ,rfl⟩ := hg
  refine ⟨σ,fun h => hne (by rw [h,map_one]),?_,?_,v,hv,he⟩
  · apply B.linearAction_injective
    rw [map_pow,map_one,hg2]
  · apply variation_det _ v (fun h => hv (by rw [h,map_zero]))
    · intro x
      refine ⟨-(2 * F v x / F v v),?_⟩
      change B.closed.linearAction σ x - x = _
      rw [he,neg_smul]
      abel
    · rw [neg_one_smul]
      exact hgv

private theorem symm_of_even (he : Even r)
    (hs : ∀ x y, F y x = (-1 : ℂ)^r * F x y) : F.IsSymm :=
  ⟨fun x y => by rw [hs y x, he.neg_one_pow, one_mul]⟩

theorem ordinary_reflection (hr : 2 ≤ r) (he : Even r)
    (hb : GaloisProperties B (@ordinaryHeight r) (fun _ => 1))
    (hf : Preserves B F) (hn : F ≠ 0) (hvar : RankOneVariation B.image) :
    HasReflection B F :=
  hb.reflection hf hn (symm_of_even he (hb.ordinary_symmetry hr hf hn).2) hvar

theorem alternating_reflection (hr : 2 ≤ r) (he : Even r)
    (hb : GaloisProperties B (@alternatingHeight r) (fun j => (-1:ℂ)^j.val))
    (hf : Preserves B F) (hn : F ≠ 0) (hvar : RankOneVariation B.image) :
    HasReflection B F :=
  hb.reflection hf hn (symm_of_even he (hb.alternating_symmetry hr hf hn).2) hvar

end GaloisProperties
end
end BinomialPowerSums.SeedGalois
