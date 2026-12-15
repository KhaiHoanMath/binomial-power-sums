import BinomialPowerSums.JetAffineRows
import BinomialPowerSums.JetPrimitiveColumns

/-!
# The high rows over the complete homogeneous field

Realize the series in any differential field containing the seed frame.
An affine combination that takes its values in the frame field would
descend by central symmetrization to a rational correction in ℂ((z)).
The Laurent classification and companion independence force it to vanish.
-/

namespace BinomialPowerSums.SeedGalois

open PeriodSubquotient CompanionJets
open FifthComplex (K L)
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

namespace AffineRows

variable (f : Label) {r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame f.order E}
  {h : Fin r → ℕ} {χ : Fin r → ℂ}

local notation "W" => Fin f.order → K
variable (hb : GaloisProperties B h χ)
  (he : B.D = SeedGalois.connection (SeedMixture.least f))
  (φ : L →ₐ[K] E) (hφ : ∀ x, (φ x)′ = φ (laurentD x))

def lifted (j : highRows f) : W →ₗ[K] E :=
  φ.toLinearMap.comp (observation f j.val)

include he hφ in
omit [IsScalarTower ℂ K E] [DifferentialAlgebra K E] in
theorem rational (j : highRows f) (w : W) :
    ∃ k : K, (lifted f φ j w)′ - lifted f φ j (B.D.deriv w) = algebraMap K E k := by
  obtain ⟨k,hk⟩ := observation_defect f j.val w
  refine ⟨k,?_⟩
  change (φ (observation f j.val w))′ - φ (observation f j.val (B.D.deriv w)) = _
  rw [he,hφ,← map_sub,hk,φ.commutes]

def combination (c : highRows f → ℂ) : W →ₗ[K] L :=
  ∑ j, RatFunc.C (c j) • observation f j.val

omit [Differential E] [DifferentialAlgebra K E] in
theorem combination_apply (c : highRows f → ℂ) (w : W) :
    φ (combination f c w) = ∑ j, c j • lifted f φ j w := by
  simp only [combination,LinearMap.sum_apply,LinearMap.smul_apply,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change φ (RatFunc.C (c j) • observation f j.val w) = c j • φ (observation f j.val w)
  rw [Algebra.smul_def,map_mul,φ.commutes,Algebra.smul_def,
    IsScalarTower.algebraMap_apply ℂ K E,RatFunc.algebraMap_eq_C]

include he hφ in
omit [DifferentialAlgebra K E] in
theorem combination_rational (c : highRows f → ℂ) (w : W) :
    ∃ k : K, (φ (combination f c w))′ - φ (combination f c (B.D.deriv w)) =
        algebraMap K E k := by
  choose a ha using fun j => rational f he φ hφ j w
  refine ⟨∑ j, RatFunc.C (c j) * a j,?_⟩
  rw [combination_apply,combination_apply,map_sum,← Finset.sum_sub_distrib,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.smul_def,Algebra.smul_def,Derivation.leibniz,
    (B.constants (algebraMap ℂ E (c j))).mpr ⟨_,rfl⟩,smul_zero,add_zero,smul_eq_mul]
  rw [← mul_sub,ha,map_mul,IsScalarTower.algebraMap_apply ℂ K E,RatFunc.algebraMap_eq_C]

theorem no_correction (c : highRows f → ℂ) (q : W →ₗ[K] K)
    (hq : (SeedGalois.connection (SeedMixture.least f)).Horizontal ComplexSeed.ambient
      ((Algebra.linearMap K L).comp q - (combination f c + combination f c))) :
    c = 0 := by
  let e := coordinates (SeedMixture.least f)
  let U := (Algebra.linearMap K L).comp q - (combination f c + combination f c)
  let v := U.comp e.symm.toLinearMap
  have hh : (SeedMixture.connection f).Horizontal ComplexSeed.ambient v := by
    intro x
    obtain ⟨w,rfl⟩ := e.surjective x
    have hd : (SeedMixture.connection f).deriv (e w) =
        e ((SeedGalois.connection (SeedMixture.least f)).deriv w) :=
      (coords_derivative (SeedMixture.least f) w).symm
    simp only [hd,v,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    exact hq w
  obtain ⟨a,ha⟩ := (SeedMixture.lowSeries_iff f _).mp ⟨v,hh,rfl⟩
  apply affine_separation f c (q (e.symm (SeedMixture.vector f 0))) a
  rw [ha]
  simp only [v,U,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.sub_apply,
    LinearMap.add_apply,Algebra.linearMap_apply,combination,LinearMap.sum_apply,
    LinearMap.smul_apply,observation,show coordinates (SeedMixture.least f) = e from rfl,
    LinearEquiv.apply_symm_apply,test_zero]

include hb he hφ

theorem nonsplitting (hn : B.HasNegation) (c : highRows f → ℂ)
    (hm : ∀ w, (∑ j, c j • lifted f φ j w) ∈ B.field) : c = 0 := by
  obtain ⟨q,hq⟩ := hb.descend_affine hn φ hφ _ (combination_rational f he φ hφ c)
    (fun w => by rw [combination_apply]; exact hm w)
  rw [he] at hq
  exact no_correction f c q hq

theorem full_relative (hn : B.HasNegation) (hv : RankOneVariation B.image) :
    AlgebraicIndependent B.Extension
      (fun p : highRows f × Fin f.order => φ (jet (f.companion p.1.val) p.2.val)) := by
  have h := hb.affine_independent hv (lifted f φ) (rational f he φ hφ)
    (nonsplitting f hb he φ hφ hn)
  simpa only [lifted,LinearMap.comp_apply,AlgHom.toLinearMap_apply,observation_single] using h

end AffineRows

end
end BinomialPowerSums.SeedGalois
