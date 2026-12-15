import BinomialPowerSums.SeedJordanReflection
import BinomialPowerSums.SeedGaloisOrigin

/-!
# Criteria for the actual solution fields

For either odd seed family an invariant nonzero form is alternating.
Fullness of the isometry group is then equivalent to irreducibility
under the unipotents and the existence of a single rank-one variation.
For ordinary exponents up to 11 and alternating exponents up to 5 the
unipotent condition follows from the local element at zero.
-/

namespace BinomialPowerSums.SeedGalois

open FifthComplex SeedJordan TensorChains SymplecticVectorOrbit
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

section General
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {G : Subgroup (V ≃ₗ[ℂ] V)} {F : LinearMap.BilinForm ℂ V}

/-- Equality with the full linear isometry group of the given form. -/
def FullIsometryGroup (G : Subgroup (V ≃ₗ[ℂ] V)) (F : LinearMap.BilinForm ℂ V) : Prop :=
  ∀ e, e ∈ G ↔ ∀ x y, F (e x) (e y) = F x y

theorem FullIsometryGroup.variation (hG : FullIsometryGroup G F)
    (hn : F ≠ 0) (ha : F.IsAlt) : RankOneVariation G := by
  obtain ⟨v,x,hx⟩ : ∃ v x, F v x ≠ 0 := by
    by_contra! he
    exact hn (LinearMap.ext fun v => LinearMap.ext (he v))
  have hv : v ≠ 0 := fun he => hx (by rw [he,map_zero]; rfl)
  refine ⟨_, (hG _).2 (transvection_preserves F ha v 1), ?_, v,hv,fun y => ?_⟩
  · intro he
    have hy := DFunLike.congr_fun he x
    change transvection F ha v 1 x = x at hy
    rw [transvection_apply,one_mul,add_eq_left] at hy
    exact smul_ne_zero hx hv hy
  · exact ⟨1 * F v y, by rw [transvection_apply,add_sub_cancel_left]⟩

theorem FullIsometryGroup.unipotents [FiniteDimensional ℂ V] (hG : FullIsometryGroup G F)
    (hir : UnipotentOrbit.GroupIrreducible G) (hn : F.Nondegenerate) (ha : F.IsAlt) :
    UnipotentOrbit.Irreducible G := by
  apply UnipotentOrbit.of_generators _ hir
  intro g hg
  refine SymplecticTransvectionGeneration.isometry_mem F ha hn _ ?_ g ((hG g).1 hg)
  intro v t
  refine Subgroup.subset_closure ⟨(hG _).2 (transvection_preserves F ha v t),2,?_⟩
  rw [pow_two]
  apply LinearMap.ext
  intro x
  rw [Module.End.mul_apply]
  change transvection F ha v t (transvection F ha v t x - x) -
    (transvection F ha v t x - x) = 0
  have hd : transvection F ha v t x - x = (t * F v x) • v := by
    rw [transvection_apply,add_sub_cancel_left]
  rw [hd,map_smul,transvection_apply,ha v,mul_zero,zero_smul,add_zero,sub_self]

end General

section Frame
variable {n r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}
  {h : Fin r → ℕ} {χ : Fin r → ℂ} {F : LinearMap.BilinForm ℂ (Fin n → ℂ)}

open GaloisProperties

theorem FullIsometryGroup.preserves (hg : FullIsometryGroup B.image F) :
    Preserves B F := fun σ => (hg _).1 ⟨σ,rfl⟩

theorem GaloisProperties.symplectic_iff (hb : GaloisProperties B h χ)
    (hn : F ≠ 0) (ha : Preserves B F → F.IsAlt) :
    FullIsometryGroup B.image F ↔
      Preserves B F ∧ RankOneVariation B.image ∧ UnipotentOrbit.Irreducible B.image := by
  constructor
  · intro hg
    have hf := hg.preserves
    exact ⟨hf,hg.variation hn (ha hf),hg.unipotents hb.group_irreducible
      (hb.nondegenerate hf hn) (ha hf)⟩
  · rintro ⟨hf,hvar,hir⟩
    exact hb.symplectic hir hf hn (ha hf) hvar

end Frame

open GaloisProperties
variable (r : ℕ) (hr : 2 ≤ r)

local instance seedJordanCriterionCharZeroL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance seedJordanCriterionDifferentialL : Differential L := ⟨CompanionJets.laurentD⟩

section Ordinary
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance seedJordanCriterionDifferentialE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
variable {F : LinearMap.BilinForm ℂ (Fin ((r+1)^2/8) → ℂ)}

theorem ordinary_symplectic_iff (ho : Odd r) (hn : F ≠ 0) :
    FullIsometryGroup (ordinaryFrame r hr).image F ↔
      Preserves (ordinaryFrame r hr) F ∧ RankOneVariation (ordinaryFrame r hr).image ∧
      UnipotentOrbit.Irreducible (ordinaryFrame r hr).image :=
  (ordinary_galois r hr).symplectic_iff hn fun hf =>
    alt_of_odd ho ((ordinary_galois r hr).ordinary_symmetry hr hf hn).2

theorem ordinary_symplectic_iff_of_le_eleven (ho : Odd r) (hle : r ≤ 11) (hn : F ≠ 0) :
    FullIsometryGroup (ordinaryFrame r hr).image F ↔
      Preserves (ordinaryFrame r hr) F ∧ RankOneVariation (ordinaryFrame r hr).image := by
  have hs : (r+1)^2/8/2 ≤ r-2 := by
    interval_cases r <;> decide
  rw [ordinary_symplectic_iff r hr ho hn,
    and_iff_left ((ordinary_galois r hr).ordinary_unipotents hr hs)]

theorem ordinary_reflection (he : Even r) (hn : F ≠ 0) (hf : Preserves (ordinaryFrame r hr) F)
    (hv : RankOneVariation (ordinaryFrame r hr).image) : HasReflection (ordinaryFrame r hr) F :=
  (ordinary_galois r hr).ordinary_reflection hr he hf hn hv

end Ordinary

section Alternating
attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul
variable {F : LinearMap.BilinForm ℂ (Fin (r^2/4) → ℂ)}

theorem alternating_symplectic_iff (ho : Odd r) (hn : F ≠ 0) :
    FullIsometryGroup (alternatingFrame r hr).image F ↔
      Preserves (alternatingFrame r hr) F ∧ RankOneVariation (alternatingFrame r hr).image ∧
      UnipotentOrbit.Irreducible (alternatingFrame r hr).image :=
  (alternating_galois r hr).symplectic_iff hn fun hf =>
    alt_of_odd ho ((alternating_galois r hr).alternating_symmetry hr hf hn).2

theorem alternating_symplectic_iff_of_le_five (ho : Odd r) (hle : r ≤ 5) (hn : F ≠ 0) :
    FullIsometryGroup (alternatingFrame r hr).image F ↔
      Preserves (alternatingFrame r hr) F ∧ RankOneVariation (alternatingFrame r hr).image := by
  have hs : r^2/4/2 ≤ r-2 := by
    interval_cases r <;> decide
  rw [alternating_symplectic_iff r hr ho hn,
    and_iff_left ((alternating_galois r hr).alternating_unipotents hr hs)]

theorem alternating_reflection (he : Even r) (hn : F ≠ 0)
    (hf : Preserves (alternatingFrame r hr) F)
    (hv : RankOneVariation (alternatingFrame r hr).image) :
    HasReflection (alternatingFrame r hr) F :=
  (alternating_galois r hr).alternating_reflection hr he hf hn hv

end Alternating
end
end BinomialPowerSums.SeedGalois
