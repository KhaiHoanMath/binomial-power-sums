import BinomialPowerSums.JetAffineDescent
import BinomialPowerSums.JetAffineIndices

/-!
# Inhomogeneous evaluations on the actual seed module

The defect of an evaluation is rational because its image modulo
rational functions is horizontal. A Laurent solution of the minimal
homogeneous equation is in the span of the low companions. Thus
rational corrections cannot remove a nonzero high combination.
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
open SeedMixture

variable (f : Label)
local notation "W" => Fin f.order → K

def test (j : Fin f.width) : block f →ₗ[K] L :=
  (basis f).constr K (fun i => jet (f.companion j) i.val)

theorem test_basis (j : Fin f.width) (i : Fin f.order) :
    test f j (basis f i) = jet (f.companion j) i.val := by
  rw [test,Module.Basis.constr_basis]

theorem test_zero (j : Fin f.width) :
    test f j (vector f 0) = series (f.companion j) := by
  let i : Fin f.order := ⟨0,Nat.zero_lt_of_lt f.homogeneous_lt_order⟩
  exact (congrArg (test f j) (SeedMixture.basis_eq f i).symm).trans (test_basis f j i)

theorem mod_ground (j : Fin f.width) (v : block f) :
    ground.mkQ (test f j v) = evaluate ground f (f.companion j) v := by
  rw [← (basis f).sum_repr v]
  simp only [map_sum,map_smul,test_basis,evaluate,Module.Basis.constr_basis]

theorem defect (j : Fin f.width) (v : block f) :
    ∃ k : K, laurentD (test f j v) - test f j ((SeedMixture.connection f).deriv v) =
      algebraMap K L k := by
  suffices laurentD (test f j v) - test f j ((SeedMixture.connection f).deriv v) ∈ ground by
    obtain ⟨k,hk⟩ := IntermediateField.mem_bot.mp this
    exact ⟨k,hk.symm⟩
  apply (Submodule.Quotient.mk_eq_zero ground).mp
  change ground.mkQ (_ - _) = 0
  rw [map_sub,sub_eq_zero,mod_ground,
    evaluate_horizontal ground ground_stable ground_one f _ (f.companion_mem j),← mod_ground]
  rfl

def observation (j : Fin f.width) : W →ₗ[K] L :=
  (test f j).comp (coordinates (least f)).toLinearMap

theorem observation_single (j : Fin f.width) (i : Fin f.order) :
    observation f j (Pi.single i 1) = jet (f.companion j) i.val := by
  have he : coordinates (least f) (Pi.single i 1) = basis f i := by
    apply Subtype.ext
    rw [coords_value,SeedMixture.basis_eq]
    simp [Pi.single_apply,vector,Algebra.smul_def,ite_mul,apply_ite]
  exact (congrArg (test f j) he).trans (test_basis f j i)

theorem observation_defect (j : Fin f.width) (w : W) :
    ∃ k : K, laurentD (observation f j w) - observation f j
      ((SeedGalois.connection (least f)).deriv w) = algebraMap K L k := by
  simp only [observation,LinearMap.comp_apply,LinearEquiv.coe_coe,coords_derivative]
  exact defect f j _

/-- No nonzero high combination agrees with a low combination up to
a rational function. Only single-label independence is used here. -/
theorem affine_separation (c : highRows f → ℂ) (q : K)
    (a : Fin f.homogeneous → ℂ)
    (he : algebraMap K L q -
        ((∑ j : highRows f, RatFunc.C (c j) • series (f.companion j.val)) +
         (∑ j : highRows f, RatFunc.C (c j) • series (f.companion j.val))) =
        lowSeries f a) : c = 0 := by
  classical
  let P : MvPolynomial (Fin f.width) K := ∑ j : highRows f,
    MvPolynomial.C (RatFunc.C (c j)) * MvPolynomial.X j.val
  let Q : MvPolynomial (Fin f.width) K := ∑ j : Fin f.homogeneous,
    MvPolynomial.C (RatFunc.C (a j)) * MvPolynomial.X (Fin.castLE
      (SeedMixture.homogeneous_le_width f) j)
  have hp : MvPolynomial.C q - (P + P) = Q := by
    apply algebraicIndependent_iff_injective_aeval.mp (LucasRelations.companions_independent f)
    simpa only [P,Q,map_add,map_sub,map_sum,map_mul,MvPolynomial.aeval_C,
      MvPolynomial.aeval_X,lowSeries,Algebra.smul_def] using he
  have hq : q = 0 := by simpa [P,Q] using congrArg MvPolynomial.constantCoeff hp
  funext j
  let u : Fin f.width → K := Pi.single j.val (1 : K)
  have hlow (i : Fin f.homogeneous) :
      u (Fin.castLE (SeedMixture.homogeneous_le_width f) i) = 0 := by
    have hne : Fin.castLE (SeedMixture.homogeneous_le_width f) i ≠ j.val := by
      intro h
      have h' : i.val = j.val.val := congrArg Fin.val h
      exact i.isLt.not_ge (h'.symm ▸ j.property)
    exact Pi.single_eq_of_ne hne _
  have hs : MvPolynomial.eval u P = RatFunc.C (c j) := by
    unfold P
    rw [map_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp [u]
    intro l _ hl
    simp [u,Pi.single_eq_of_ne (show l.val ≠ j.val from fun h => hl (Subtype.ext h))]
  have ht : MvPolynomial.eval u Q = 0 := by simp [Q,hlow]
  have hh := congrArg (MvPolynomial.eval u) hp
  rw [map_sub,map_add,hs,ht,hq,map_zero,map_zero,zero_sub,neg_eq_zero,← two_mul] at hh
  exact RatFunc.C_injective ((mul_eq_zero.mp hh).resolve_left two_ne_zero |>.trans
    (map_zero _).symm)

end AffineRows

end
end BinomialPowerSums.SeedGalois
