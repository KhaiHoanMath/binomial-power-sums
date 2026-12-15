import BinomialPowerSums.SeedGaloisSubgroup
import BinomialPowerSums.SeedGaloisUnipotent
import BinomialPowerSums.SeedJordanVariation

/-!
# A symplectic criterion on the generated solution field

A single nonidentity rank-one variation and a nonzero alternating
invariant form produce a full line of transvections by interpolation.
If the unipotents act irreducibly, the resulting image is the entire
symplectic group. The seed criteria use the actual Jordan pattern at
zero to prove irreducibility under the indicated size bound.
-/

namespace BinomialPowerSums.SeedGalois

open TensorChains SeedJordan SymplecticVectorOrbit SymplecticTransvectionClosure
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

/-- Some group element differs from the identity by a map of rank one. -/
def RankOneVariation {W : Type*} [AddCommGroup W] [Module ℂ W]
    (G : Subgroup (W ≃ₗ[ℂ] W)) : Prop :=
  ∃ g ∈ G, g ≠ 1 ∧ ∃ v : W, v ≠ 0 ∧ ∀ x, ∃ c : ℂ, g x - x = c • v

/-- Scaling a square-zero variation in the linear action. -/
theorem Frame.unipotent_scaling {g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)} (hg : g ∈ B.image)
    (hs : ∀ x, g (g x - x) = g x - x) (t : ℂ) :
    ∃ e ∈ B.image, ∀ x, e x = x + t • (g x - x) := by
  obtain ⟨σ,rfl⟩ := hg
  have hz : (B.closed.actionMatrix σ - 1)^2 = 0 := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [pow_two,map_mul,map_zero]
    apply LinearMap.ext
    intro x
    rw [Module.End.mul_apply]
    change (B.closed.actionMatrix σ - 1).mulVec
      ((B.closed.actionMatrix σ - 1).mulVec x) = 0
    simp only [Matrix.sub_mulVec,Matrix.one_mulVec]
    exact sub_eq_zero.mpr (hs x)
  obtain ⟨τ,he⟩ := B.closed.unipotent_line B.closed_generates σ hz t
  refine ⟨_,⟨τ,rfl⟩,fun x => ?_⟩
  change (B.closed.actionMatrix τ).mulVec x =
    x + t • ((B.closed.actionMatrix σ).mulVec x - x)
  rw [he,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    Matrix.sub_mulVec,Matrix.one_mulVec]

namespace GaloisProperties

variable {F : LinearMap.BilinForm ℂ (Fin n → ℂ)}

theorem Preserves.image (hf : Preserves B F) :
    ∀ g ∈ B.image, ∀ x y, F (g x) (g y) = F x y := by
  rintro _ ⟨σ,rfl⟩
  exact hf σ

/-- One variation supplies an entire transvection subgroup. -/
theorem rank_one_axis (hb : GaloisProperties B h χ)
    (hf : Preserves B F) (hn : F ≠ 0) (ha : F.IsAlt)
    (hvar : RankOneVariation B.image) :
    ∃ v : (Fin n → ℂ), v ≠ 0 ∧ Axis F ha B.image v := by
  obtain ⟨g,hg,hne,hline⟩ := hvar
  obtain ⟨v,hv,t,ht,he⟩ := SeedJordanVariation.alternating F ha
    (hb.nondegenerate hf hn) g (hf.image g hg) hne hline
  have hd (x : (Fin n → ℂ)) : g x - x = (t * F v x) • v := by
    rw [he,add_sub_cancel_left]
  have hs (x : (Fin n → ℂ)) : g (g x - x) = g x - x := by
    rw [hd,map_smul,he,ha v,mul_zero,zero_smul,add_zero]
  refine ⟨v,hv,fun s => ?_⟩
  obtain ⟨e,heG,he'⟩ := Frame.unipotent_scaling hg hs (s/t)
  have heq : e = transvection F ha v s := by
    apply LinearEquiv.ext
    intro x
    rw [he',hd,smul_smul,← mul_assoc,div_mul_cancel₀ _ ht,transvection_apply]
  exact heq ▸ heG

/-- The criterion refers to all differential automorphisms of the
generated field through `B.image`. -/
theorem symplectic (hb : GaloisProperties B h χ)
    (hir : UnipotentOrbit.Irreducible B.image)
    (hf : Preserves B F) (hn : F ≠ 0) (ha : F.IsAlt)
    (hvar : RankOneVariation B.image) (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    e ∈ B.image ↔ ∀ x y, F (e x) (e y) = F x y :=
  UnipotentOrbit.symplectic _ hir F ha (hb.nondegenerate hf hn)
    hf.image (hb.rank_one_axis hf hn ha hvar) e

theorem alt_of_odd (ho : Odd r)
    (hs : ∀ x y, F y x = (-1 : ℂ)^r * F x y) : F.IsAlt := by
  intro x
  have he := hs x x
  rw [ho.neg_one_pow,neg_one_mul] at he
  linear_combination he / 2

/-- Odd exponents, ordinary rows. The two remaining inputs are an
invariant form and one rank-one variation. -/
theorem ordinary_symplectic (hr : 2 ≤ r) (ho : Odd r)
    (hb : GaloisProperties B (@ordinaryHeight r) (fun _ => 1))
    (hsize : n/2 ≤ r-2) (hf : Preserves B F) (hn : F ≠ 0)
    (hvar : RankOneVariation B.image) (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    e ∈ B.image ↔ ∀ x y, F (e x) (e y) = F x y :=
  hb.symplectic (hb.ordinary_unipotents hr hsize) hf hn
    (alt_of_odd ho (hb.ordinary_symmetry hr hf hn).2) hvar e

/-- Odd exponents, alternating rows, over the original parameter. -/
theorem alternating_symplectic (hr : 2 ≤ r) (ho : Odd r)
    (hb : GaloisProperties B (@alternatingHeight r) (fun j => (-1:ℂ)^j.val))
    (hsize : n/2 ≤ r-2) (hf : Preserves B F) (hn : F ≠ 0)
    (hvar : RankOneVariation B.image) (e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    e ∈ B.image ↔ ∀ x y, F (e x) (e y) = F x y :=
  hb.symplectic (hb.alternating_unipotents hr hsize) hf hn
    (alt_of_odd ho (hb.alternating_symmetry hr hf hn).2) hvar e

end GaloisProperties

end
end BinomialPowerSums.SeedGalois
