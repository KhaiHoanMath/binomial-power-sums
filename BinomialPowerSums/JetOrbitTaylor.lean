import BinomialPowerSums.JetOrbitInitial
import BinomialPowerSums.SeedGaloisTaylorPairs

/-!
# The prescribed first homogeneous block in the Taylor field

These statements take place in the original parameter. For the
alternating quartic and ordinary fifth powers, the image hypothesis
has already been proved.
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

local instance initialCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance initialDiffL : Differential L := ⟨CompanionJets.laurentD⟩

private theorem descend_block {F : Type} [Field F] [Algebra K F] [Differential F]
    (φ : L →ₐ[K] F) (hφ : ∀ a : L, (φ a)′ = φ (CompanionJets.laurentD a))
    (u : ℕ → ℂ) {d : ℕ}
    : AlgebraicIndependent K (fun i : Fin d =>
      Differential.deriv^[i.val] (φ (jet u 0))) ↔
    AlgebraicIndependent K (fun i : Fin d => jet u i.val) := by
  have hd (i : ℕ) : Differential.deriv^[i] (φ (jet u 0)) = φ (jet u i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih,hφ]
      exact congrArg φ (deriv_jet u i)
  simp_rw [hd]
  exact ⟨fun hi => AlgebraicIndependent.of_comp φ hi,fun hi => hi.map' φ.injective⟩

section
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance initialDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

theorem ordinary_taylor_initial (r : ℕ) (hr : 3 ≤ r) (u : ℕ → ℂ) (hu : u ≠ 0)
    (hc : ∃ c : Fin ((r+2)/4) → ℂ,
      ∀ n, u n = ∑ j, c j * (ordinaryCompanion r j.val n : ℂ))
    (hg : ClassicalImage r (ordinaryFrame r (by omega))) :
    AlgebraicIndependent K (fun i : Fin (blockLength ((r+1)^2/8) r 0) => jet u i.val) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hm := (ordinary_taylor_iff s u).mpr hc
  have hi := ordinary_initial _ hr _ hm
    (fun h => hu (constantSeries_injective (h.trans (map_zero _).symm))) hg
  rw [realize_constant] at hi
  let φ : L →ₐ[K] E :=
    { QuarticJet.Frobenius.coefficient with commutes' := fun _ => rfl }
  exact (descend_block φ (fun a => FormalLog.derivative_coefficient L QuarticJet.x⁻¹ a) u).mp hi

theorem ordinary_taylor_dependence (r : ℕ) (hr : 3 ≤ r) (u : ℕ → ℂ) (hu : u ≠ 0)
    (hc : ∃ c : Fin ((r+2)/4) → ℂ,
      ∀ n, u n = ∑ j, c j * (ordinaryCompanion r j.val n : ℂ))
    (hev : Even r) :
    ¬ AlgebraicIndependent K (fun i : Fin ((r+1)^2/8) => jet u i.val) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hm := (ordinary_taylor_iff s u).mpr hc
  have hi := ordinary_dependence _ hr _ hm
    (fun h => hu (constantSeries_injective (h.trans (map_zero _).symm))) hev
  rw [realize_constant] at hi
  let φ : L →ₐ[K] E :=
    { QuarticJet.Frobenius.coefficient with commutes' := fun _ => rfl }
  exact mt (descend_block φ (fun a => FormalLog.derivative_coefficient L QuarticJet.x⁻¹ a) u).mpr hi

theorem ordinary_seed_jets (r : ℕ) (hr : 3 ≤ r)
    (hg : ClassicalImage r (ordinaryFrame r (by omega))) :
    AlgebraicIndependent K (fun i : Fin (blockLength ((r+1)^2/8) r 0) =>
      jet (fun n => (ordinary r n : ℂ)) i.val) := by
  refine ordinary_taylor_initial r hr _ ?_ ?_ hg
  · intro h
    simpa using congrFun h 0
  · let k : Fin ((r+2)/4) := ⟨0,by omega⟩
    refine ⟨Pi.single k 1,fun n => ?_⟩
    simp [Pi.single_apply,ite_mul,k]

theorem ordinary_seed_dependence (r : ℕ) (hr : 3 ≤ r)
    (hev : Even r) :
    ¬ AlgebraicIndependent K (fun i : Fin ((r+1)^2/8) =>
      jet (fun n => (ordinary r n : ℂ)) i.val) := by
  refine ordinary_taylor_dependence r hr _ ?_ ?_ hev
  · intro h
    simpa using congrFun h 0
  · let k : Fin ((r+2)/4) := ⟨0,by omega⟩
    refine ⟨Pi.single k 1,fun n => ?_⟩
    simp [Pi.single_apply,ite_mul,k]

theorem ordinary_five_jets :
    AlgebraicIndependent K (fun i : Fin 4 => jet (fun n => (ordinary 5 n : ℂ)) i.val) :=
  ordinary_seed_jets 5 (by decide) ordinary_five_image

end

section
attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

theorem lift_signed_column (u : ℕ → ℂ) (g : LogSeries ℂ)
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

theorem alternating_taylor_initial (r : ℕ) (hr : 3 ≤ r) (u : ℕ → ℂ) (hu : u ≠ 0)
    (hc : ∃ c : Fin ((r+2)/4) → ℂ,
      ∀ n, u n = ∑ j, c j * (alternatingCompanion r j.val n : ℂ))
    (hg : ClassicalImage r (alternatingFrame r (by omega))) :
    AlgebraicIndependent K (fun i : Fin (blockLength (r^2/4) r 0) => jet u i.val) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hm := (alternating_taylor_iff s u).mpr hc
  obtain ⟨g,hg0,_,ho,he⟩ := (mem_alternatingTaylorDescent_iff _ _).mp hm
  have hne : g ≠ 0 := by
    intro hz
    rw [hz,map_zero] at he
    exact hu (constantSeries_injective (he.symm.trans (map_zero _).symm))
  have hi := alternating_initial _ hr _ hg0 hne hg
  rw [lift_signed_column u g ho he] at hi
  let φ : L →ₐ[K] E :=
    { signedLaurent.toRingHom with commutes' := fun _ => rfl }
  apply (descend_block φ signedLaurent_derivative u).mp
  rw [show φ (jet u 0) = _ from signedLaurent_emb u]
  exact hi

theorem alternating_taylor_dependence (r : ℕ) (hr : 3 ≤ r) (u : ℕ → ℂ) (hu : u ≠ 0)
    (hc : ∃ c : Fin ((r+2)/4) → ℂ,
      ∀ n, u n = ∑ j, c j * (alternatingCompanion r j.val n : ℂ))
    (hev : Even r) :
    ¬ AlgebraicIndependent K (fun i : Fin (r^2/4) => jet u i.val) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hm := (alternating_taylor_iff s u).mpr hc
  obtain ⟨g,hg0,_,ho,he⟩ := (mem_alternatingTaylorDescent_iff _ _).mp hm
  have hne : g ≠ 0 := by
    intro hz
    rw [hz,map_zero] at he
    exact hu (constantSeries_injective (he.symm.trans (map_zero _).symm))
  have hi := alternating_dependence _ hr _ hg0 hne hev
  rw [lift_signed_column u g ho he] at hi
  let φ : L →ₐ[K] E :=
    { signedLaurent.toRingHom with commutes' := fun _ => rfl }
  apply mt (descend_block φ signedLaurent_derivative u).mpr
  rw [show φ (jet u 0) = _ from signedLaurent_emb u]
  exact hi

theorem alternating_seed_jets (r : ℕ) (hr : 3 ≤ r)
    (hg : ClassicalImage r (alternatingFrame r (by omega))) :
    AlgebraicIndependent K (fun i : Fin (blockLength (r^2/4) r 0) =>
      jet (fun n => (alternating r n : ℂ)) i.val) := by
  refine alternating_taylor_initial r hr _ ?_ ?_ hg
  · intro h
    simpa using congrFun h 0
  · let k : Fin ((r+2)/4) := ⟨0,by omega⟩
    refine ⟨Pi.single k 1,fun n => ?_⟩
    simp [Pi.single_apply,ite_mul,k]

theorem alternating_seed_dependence (r : ℕ) (hr : 3 ≤ r)
    (hev : Even r) :
    ¬ AlgebraicIndependent K (fun i : Fin (r^2/4) =>
      jet (fun n => (alternating r n : ℂ)) i.val) := by
  refine alternating_taylor_dependence r hr _ ?_ ?_ hev
  · intro h
    simpa using congrFun h 0
  · let k : Fin ((r+2)/4) := ⟨0,by omega⟩
    refine ⟨Pi.single k 1,fun n => ?_⟩
    simp [Pi.single_apply,ite_mul,k]

theorem alternating_four_dependence :
    ¬ AlgebraicIndependent K (fun i : Fin 4 => jet (fun n => (alternating 4 n : ℂ)) i.val) :=
  alternating_seed_dependence 4 (by decide) (by decide)

theorem alternating_four_jets :
    AlgebraicIndependent K (fun i : Fin 3 => jet (fun n => (alternating 4 n : ℂ)) i.val) :=
  alternating_seed_jets 4 (by decide) alternating_four_image

end

end
end BinomialPowerSums.SeedGalois
