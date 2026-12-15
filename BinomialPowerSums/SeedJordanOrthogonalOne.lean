import Mathlib.LinearAlgebra.UnitaryGroup
import BinomialPowerSums.SeedJordanQuadratic
import BinomialPowerSums.SeedGaloisOrigin

/-!
# The full orthogonal image in rank one

A nonzero horizontal solution satisfies `(1 - 4z) b² ∈ ℂˣ`, so its
differential Galois group acts by signs. If only the positive sign
occurred, the fixed-field theorem would make `b` rational, contrary
to the odd degree of the factor. Both signs therefore occur on the
actual generated field for either seed.
-/

namespace BinomialPowerSums.SeedJordanQuadratic

open SeedGalois ComplexSeed SeedJordan
open FifthComplex (K L E)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

abbrev MatrixOne := Matrix (Fin 1) (Fin 1) ℂ

variable {F : Type} [Field F] [Algebra K F] [Algebra ℂ F] [Differential F]
    (B : Frame 1 F)

private def value : F := B.u 0 generator

private theorem value_ne : value B ≠ 0 := by
  have hd : B.matrix.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp B.matrix_isUnit)
  rw [Matrix.det_fin_one] at hd
  exact hd

private theorem acts (σ : automorphisms F) :
    σ.val (value B) = algebraMap ℂ F (B.actionMatrix σ 0 0) * value B := by
  rw [value, B.action_formula, Fin.sum_univ_one]

variable [DifferentialAlgebra K F]

private theorem constant_square (he : factor • B.D.deriv generator = (2 : K) • generator) :
    ∃ c : ℂ, algebraMap K F factor * value B ^ 2 = algebraMap ℂ F c := by
  apply (B.constants _).mp
  have hr : algebraMap K F factor * (value B)′ = 2 * value B := by
    have h := congrArg (B.u 0) he
    rw [map_smul, map_smul, Algebra.smul_def, Algebra.smul_def, map_ofNat] at h
    rw [value, B.horizontal]
    exact h
  rw [pow_two, Derivation.leibniz, Derivation.leibniz, deriv_algebraMap,
    factor_derivative, map_neg, map_ofNat]
  simp only [smul_eq_mul]
  linear_combination 2 * value B * hr

variable [IsScalarTower ℂ K F]

private theorem scalar_square (he : factor • B.D.deriv generator = (2 : K) • generator)
    (σ : automorphisms F) : (B.actionMatrix σ 0 0)^2 = 1 := by
  obtain ⟨c,hc⟩ := constant_square B he
  have hv := congrArg σ.val hc
  rw [Frame.automorphism_constant, ← hc, map_mul, σ.val.commutes, map_pow, acts, mul_pow] at hv
  apply (algebraMap ℂ F).injective
  rw [map_pow, map_one]
  have ha := (map_ne_zero_iff _ (algebraMap K F).injective).mpr factor_ne_zero
  apply mul_right_cancel₀ (pow_ne_zero 2 (value_ne B))
  rw [one_mul]
  exact mul_left_cancel₀ ha hv

private theorem negative_occurs (hgen : B.field = ⊤)
    (he : factor • B.D.deriv generator = (2 : K) • generator) :
    ∃ σ : automorphisms F, B.actionMatrix σ 0 0 = -1 := by
  by_contra! h
  have hfix (σ : automorphisms F) : σ.val (value B) = value B := by
    have hpos := (sq_eq_one_iff.mp (scalar_square B he σ)).resolve_right (h σ)
    rw [acts, hpos, map_one, one_mul]
  obtain ⟨u,hu⟩ := (B.fixed hgen (value B)).mp hfix
  have hun : u ≠ 0 := by
    intro heq
    rw [heq, map_zero] at hu
    exact value_ne B hu.symm
  obtain ⟨c,hc⟩ := constant_square B he
  apply no_square_constant u hun c
  apply (algebraMap K F).injective
  rw [map_mul, map_pow, hu, hc, IsScalarTower.algebraMap_apply ℂ K F]

/-- The exact differential Galois image of the central binomial
connection in any generated solution frame. -/
theorem central_image (hgen : B.field = ⊤) {u : ℕ → ℂ} (hm : Least u 1)
    (hu : ∀ n, u n = (n.centralBinom : ℂ)) (hD : B.D = connection hm)
    (A : MatrixOne) :
    (∃ σ : automorphisms F, B.actionMatrix σ = A) ↔ A = 1 ∨ A = -1 := by
  have he : factor • B.D.deriv generator = (2 : K) • generator := by
    rw [hD]
    exact generator_relation hm hu
  have extOne (M N : MatrixOne) (h : M 0 0 = N 0 0) : M = N := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h]
  constructor
  · rintro ⟨σ,rfl⟩
    rcases sq_eq_one_iff.mp (scalar_square B he σ) with hp|hn
    · exact Or.inl (extOne _ _ (by simpa using hp))
    · exact Or.inr (extOne _ _ (by simpa using hn))
  · rintro (rfl | rfl)
    · exact ⟨1, B.actionMatrix_one⟩
    · obtain ⟨σ,hσ⟩ := negative_occurs B hgen he
      exact ⟨σ, extOne _ _ (by simpa using hσ)⟩

theorem orthogonal_iff (A : MatrixOne) :
    A.transpose * A = 1 ↔ A = 1 ∨ A = -1 := by
  constructor
  · intro h
    have he := congrArg (fun M : MatrixOne => M 0 0) h
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
      Matrix.one_apply_eq, ← pow_two] at he
    rcases sq_eq_one_iff.mp he with hp | hn
    · left; ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simpa using hp
    · right; ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simpa using hn
  · rintro (rfl | rfl) <;> simp

attribute [local instance] starRingOfComm

/-- The representation identifies the automorphism group with the
full one-dimensional orthogonal group over the complex numbers. -/
def orthogonalEquiv (C : Frame 1 F) (hgen : C.field = ⊤)
    (h : ∀ A : MatrixOne, (∃ σ, C.actionMatrix σ = A) ↔ A.transpose * A = 1) :
    automorphisms F ≃* Matrix.orthogonalGroup (Fin 1) ℂ := by
  let f : automorphisms F →* Matrix.orthogonalGroup (Fin 1) ℂ :=
    { toFun := fun σ => ⟨C.actionMatrix σ, (Matrix.mem_orthogonalGroup_iff' (Fin 1) ℂ).mpr
        ((h _).mp ⟨σ,rfl⟩)⟩
      map_one' := Subtype.ext C.actionMatrix_one
      map_mul' := fun σ τ => Subtype.ext (C.actionMatrix_mul σ τ) }
  apply MulEquiv.ofBijective f
  constructor
  · intro σ τ he
    exact C.faithful hgen (Units.ext (congrArg Subtype.val he))
  · intro M
    obtain ⟨σ,hσ⟩ := (h M.val).mpr ((Matrix.mem_orthogonalGroup_iff' (Fin 1) ℂ).mp M.prop)
    exact ⟨σ,Subtype.ext hσ⟩

local instance seedJordanOrthogonalOneCharZeroL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective

section Ordinary

attribute [local instance] FifthComplex.logarithmAlgebra FifthComplex.logarithmDifferentialAlgebra
  ordinaryTower
local instance seedJordanOrthogonalOneDifferentialE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

theorem ordinary_orthogonal_one (A : MatrixOne) :
    (∃ σ, (ordinaryFrame 2 (le_refl 2)).closed.actionMatrix σ = A) ↔ A.transpose * A = 1 := by
  let B := ordinaryFrame 2 (le_refl 2)
  rw [orthogonal_iff]
  exact central_image B.closed B.closed_generates (ordinary_least 2 (by decide))
    (fun n => by simp [ordinarySeries,ordinary_two]) rfl A

def ordinaryOrthogonalEquiv :
    automorphisms (ordinaryFrame 2 (le_refl 2)).Extension ≃*
      Matrix.orthogonalGroup (Fin 1) ℂ :=
  orthogonalEquiv (ordinaryFrame 2 (le_refl 2)).closed
    (ordinaryFrame 2 (le_refl 2)).closed_generates ordinary_orthogonal_one

end Ordinary

section Alternating

attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

theorem alternating_orthogonal_one (A : MatrixOne) :
    (∃ σ, (alternatingFrame 2 (le_refl 2)).closed.actionMatrix σ = A) ↔ A.transpose * A = 1 := by
  let B := alternatingFrame 2 (le_refl 2)
  rw [orthogonal_iff]
  exact central_image B.closed B.closed_generates (alternating_least 2 (by decide))
    (fun n => by simp [alternatingSeries,alternating_two]) rfl A

def alternatingOrthogonalEquiv :
    automorphisms (alternatingFrame 2 (le_refl 2)).Extension ≃*
      Matrix.orthogonalGroup (Fin 1) ℂ :=
  orthogonalEquiv (alternatingFrame 2 (le_refl 2)).closed
    (alternatingFrame 2 (le_refl 2)).closed_generates alternating_orthogonal_one

end Alternating

end
end BinomialPowerSums.SeedJordanQuadratic
