import BinomialPowerSums.SeedMixtureDisjoint
import BinomialPowerSums.SeedMixtureCompanions

/-!
# Horizontal morphisms between the simple seed connections

The arithmetic independence of each seed over all derivatives of the
other seeds distinguishes the blocks even when their ranks agree.
The same argument shows that every horizontal endomorphism is scalar
over the constants. No differential Galois group computation is used.
-/

namespace BinomialPowerSums.SeedMixture

open PeriodSubquotient CompanionJets LucasRelations PrimeJet
open scoped RatFunc LaurentSeries Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

theorem block_mem (f : Label) {E : IntermediateField K L}
    (he : ∀ n, jet (f.companion f.seedIndex) n ∈ E) (x : block f) : x.val ∈ E := by
  have h : block f ≤ E.toSubalgebra.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change ComplexSeed.jet f.source i.val ∈ E
    rw [jet_eq]
    exact he i.val
  exact h x.prop

theorem horizontal_value {f g : Label} (φ : block f →ₗ[K] block g)
    (hφ : (connection f).Horizontal (connection g) φ) :
    ∃ c : ℂ, (φ (vector f 0)).val = RatFunc.C c • series (f.companion f.seedIndex) := by
  refine horizontal_scalar f ((block g).subtype.comp φ) ?_ ?_
  · intro x
    rw [LinearMap.comp_apply,hφ]
    rfl
  · exact block_mem g (fun n =>
      IntermediateField.subset_adjoin K seeds ⟨g,g.seedIndex,rfl,n,rfl⟩) (φ (vector f 0))

/-- The two signs and all exponents at least three are distinguished
as differential modules, including all coincidences of differential order. -/
theorem inequivalent : Pairwise fun f g => Inequivalent (connection f) (connection g) := by
  intro f g hfg e he
  obtain ⟨c,hc⟩ := horizontal_value e.toLinearMap he
  let E := seedDifferentialField {g}
  have hy : (e (vector f 0)).val ∈ E :=
    block_mem g (fun n => seed_jet_mem {g} ⟨g,rfl⟩ n) _
  have hn : RatFunc.C c ≠ 0 := by
    intro h
    have hz : e (vector f 0) = 0 := Subtype.ext (by
      change (e.toLinearMap (vector f 0)).val = 0
      rw [hc,h,Algebra.smul_def,map_zero,zero_mul])
    exact vector_ne_zero f (e.injective (hz.trans (map_zero e).symm))
  have hm : series (f.companion f.seedIndex) ∈ E := by
    change (e.toLinearMap (vector f 0)).val ∈ E at hy
    rw [hc,Algebra.smul_def] at hy
    have h := E.mul_mem (E.inv_mem (E.algebraMap_mem (RatFunc.C c))) hy
    rwa [inv_mul_cancel_left₀ ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hn)] at h
  let i : ↥({g}ᶜ : Set Label) := ⟨f,hfg⟩
  exact (unselected_seeds_over_seed_differentialField {g}).transcendental i
    (isAlgebraic_algebraMap (A := L) (⟨_,hm⟩ : E))

theorem constant_deriv (c : ℂ) : (RatFunc.C c : K)′ = 0 := by
  change FifthComplex.parameter.deriv _ = 0
  rw [← RatFunc.algebraMap_C,FifthComplex.parameter_polynomial,Polynomial.derivative_C,map_zero]

/-- Schur's lemma with explicit constants, over the rational function field. -/
theorem endomorphism (f : Label) (φ : block f →ₗ[K] block f)
    (hφ : (connection f).Horizontal (connection f) φ) :
    ∃ c : ℂ, ∀ x, φ x = RatFunc.C c • x := by
  obtain ⟨c,hc⟩ := horizontal_value φ hφ
  have hv (n : ℕ) : φ (vector f n) = RatFunc.C c • vector f n := by
    induction n with
    | zero =>
      apply Subtype.ext
      rw [hc]
      change _ = RatFunc.C c • ComplexSeed.jet f.source 0
      rw [jet_eq]
      rfl
    | succ n ih =>
      rw [← step,hφ,ih,Connection.leibniz,constant_deriv,zero_smul,zero_add]
  refine ⟨c,fun x => ?_⟩
  rw [← (basis f).sum_repr x,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,basis_eq,hv,smul_comm]

end
end BinomialPowerSums.SeedMixture
