import BinomialPowerSums.SeedGaloisHomogeneous

/-!
# Every nonzero linear combination in the canonical Taylor space

No restriction on the initial order of the consecutive pair is needed.
The signed calculation descends from the logarithmic frame in x to
the Laurent field in the original parameter z.
-/

namespace BinomialPowerSums.SeedGalois

open FifthComplex SeedJordan SeedScalarTaylorContinuation SeedFactorialContinuation
  SeedScalarProductRankContinuation ComplexSeed Companions
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 5000

local instance taylorCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance taylorDiffL : Differential L := ⟨CompanionJets.laurentD⟩

private theorem descend_pair {F : Type} [Field F] [Algebra K F] [Differential F]
    (φ : L →ₐ[K] F) (hφ : ∀ a : L, (φ a)′ = φ (CompanionJets.laurentD a))
    (u : ℕ → ℂ) (k : ℕ)
    (h : AlgebraicIndependent K ![Differential.deriv^[k] (φ (jet u 0)),
      Differential.deriv^[k+1] (φ (jet u 0))]) :
    AlgebraicIndependent K ![jet u k,jet u (k+1)] := by
  have hd (i : ℕ) : Differential.deriv^[i] (φ (jet u 0)) = φ (jet u i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih,hφ]
      exact congrArg φ (deriv_jet u i)
  apply AlgebraicIndependent.of_comp φ
  rw [hd,hd] at h
  convert h using 1
  funext i
  fin_cases i <;> rfl

section
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance taylorDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

theorem ordinary_taylor_pair (r : ℕ) (hr : 3 ≤ r) (u : ℕ → ℂ) (hu : u ≠ 0)
    (hc : ∃ c : Fin ((r+2)/4) → ℂ,
      ∀ n, u n = ∑ j, c j * (ordinaryCompanion r j.val n : ℂ)) (k : ℕ) :
    AlgebraicIndependent K ![jet u k,jet u (k+1)] := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hm := (ordinary_taylor_iff s u).mpr hc
  have hi := ordinary_homogeneous _ hr _ hm
    (fun h => hu (constantSeries_injective (h.trans (map_zero _).symm))) k
  rw [realize_constant] at hi
  let φ : L →ₐ[K] E :=
    { QuarticJet.Frobenius.coefficient with commutes' := fun _ => rfl }
  exact descend_pair φ (fun a => FormalLog.derivative_coefficient L QuarticJet.x⁻¹ a) u k hi

end

section
attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

private theorem lift_even (u : ℕ → ℂ) (g : LogSeries ℂ)
    (ho : ∀ n, g (2*n+1) = 0) (he : evenPullback g = constantSeries u) :
    g = constantSeries (SeedPropagation.Descent.signed u) := by
  funext m
  rcases show m = 2*(m/2) ∨ m = 2*(m/2)+1 by omega with h|h
  · have hv := congrFun he (m/2)
    change (-1 : ℂ)^(m/2) • g (2*(m/2)) = Polynomial.C (u (m/2)) at hv
    conv_lhs => rw [h]
    rw [constantSeries_apply,SeedPropagation.Descent.signed,if_pos (by omega),map_mul,
      ← Polynomial.smul_eq_C_mul,← hv,smul_smul,← pow_add,← two_mul,pow_mul,neg_one_sq,
      one_pow,one_smul]
  · conv_lhs => rw [h,ho]
    rw [constantSeries_apply,SeedPropagation.Descent.signed,if_neg (by omega),map_zero]

theorem alternating_taylor_pair (r : ℕ) (hr : 3 ≤ r) (u : ℕ → ℂ) (hu : u ≠ 0)
    (hc : ∃ c : Fin ((r+2)/4) → ℂ,
      ∀ n, u n = ∑ j, c j * (alternatingCompanion r j.val n : ℂ)) (k : ℕ) :
    AlgebraicIndependent K ![jet u k,jet u (k+1)] := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hm := (alternating_taylor_iff s u).mpr hc
  obtain ⟨g,hg,_,ho,he⟩ := (mem_alternatingTaylorDescent_iff _ _).mp hm
  have hne : g ≠ 0 := by
    intro hz
    rw [hz,map_zero] at he
    exact hu (constantSeries_injective (he.symm.trans (map_zero _).symm))
  have hi := alternating_homogeneous _ hr _ hg hne k
  rw [lift_even u g ho he] at hi
  let φ : L →ₐ[K] E :=
    { signedLaurent.toRingHom with commutes' := fun _ => rfl }
  apply descend_pair φ signedLaurent_derivative
  rw [show φ (jet u 0) = _ from signedLaurent_emb u]
  exact hi

end

end
end BinomialPowerSums.SeedGalois
