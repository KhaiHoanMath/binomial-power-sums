import BinomialPowerSums.SeedMixtureShift

/-!
# Laurent solutions of the two minimal equations

A horizontal ℂ(z)-linear map to ℂ((z)) takes the cyclic generator to a
Taylor series, in the span of the first ⌊(r+2)/4⌋ companions. To detect
poles, shift both the cyclic generator and its image by the same power
of z. In the alternating case this shift acts through an even shift in
the quadratic variable, with the sign (-1)ⁿ.
-/

namespace BinomialPowerSums.SeedMixture

open Polynomial SeedFactorialContinuation SeedPropagation SeedPropagation.Descent
  SeedScalarTaylorContinuation SeedScalarProductRankContinuation SeedIndicialBound
  PeriodSubquotient CompanionJets Companions
open scoped RatFunc LaurentSeries Differential PowerSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

private theorem unshift {n : ℕ} {v : ℕ → ℂ} {w : LogSeries ℂ}
    (he : shift n w = constantSeries v) :
    ∃ u : ℕ → ℂ, w = constantSeries u ∧ v = shifted n u := by
  let u (j : ℕ) := v (j+n)
  have hw : w = constantSeries u := by
    funext j
    simpa [shift,u] using congrFun he (j+n)
  refine ⟨u,hw,constantSeries_injective ?_⟩
  rw [constant_shift,← hw,he]

private theorem horizontal_equation (f : Label) (φ : block f →ₗ[K] L)
    (hφ : (connection f).Horizontal ComplexSeed.ambient φ) :
    ∃ (n : ℕ) (v : ℕ → ℂ) (d : ℕ) (Q : Fin (d+1) → ℂ[X]),
      ComplexSeed.jet v 0 = (RatFunc.X : K)^n • φ (vector f 0) ∧
      Q ≠ 0 ∧ (∀ i, (Q i).natDegree ≤ f.order) ∧
      applyOperator Q (shift n (constantSeries f.source)) = 0 ∧
      applyOperator Q (constantSeries v) = 0 := by
  obtain ⟨n,v,hv⟩ := laurent_shift (φ (vector f 0))
  let w := (RatFunc.X : K)^n • vector f 0
  let Z (i : Fin (f.order+1)) := ((connection f).deriv^[i.val]) w
  have hfin : Module.Finite K (block f) :=
    Module.Finite.of_basis (basis f)
  have hdep : ¬ LinearIndependent K Z := by
    intro h
    have hle := h.fintype_card_le_finrank
    rw [rank,Fintype.card_fin] at hle
    omega
  obtain ⟨R,hR,hne⟩ := (Fintype.not_linearIndependent_iff (R := RatFunc ℂ) (v := Z)).mp hdep
  obtain ⟨c,_,d,Q,hQ,ho,he⟩ := ComplexSeed.scaled_uniform R hne
  have hkill (ψ : block f →ₗ[K] L) (hψ : (connection f).Horizontal ComplexSeed.ambient ψ)
      (u : ℕ → ℂ) (hu : ComplexSeed.jet u 0 = ψ w) :
      applyOperator Q (constantSeries u) = 0 := by
    have hZ (i : Fin (f.order+1)) : ComplexSeed.jet u i.val = ψ (Z i) := by
      rw [← ComplexSeed.iterate_jet,hu]
      exact ((show Function.Semiconj ψ (connection f).deriv ComplexSeed.ambient.deriv from hψ).iterate_right i.val w).symm
    have hr := congrArg ψ hR
    rw [map_sum,map_zero] at hr
    simp only [map_smul,← hZ] at hr
    have hh := he u
    change (HahnSeries.ofPowerSeries ℤ ℂ) (PowerSeries.mk (output Q u)) =
      c • ∑ i, R i • ComplexSeed.jet u i.val at hh
    rw [hr,Algebra.smul_def c,mul_zero,map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective] at hh
    have hz : output Q u = 0 := by
      funext j
      simpa using congrArg (PowerSeries.coeff j) hh
    rw [action_output,hz,map_zero]
  refine ⟨n,v,d,Q,hv,hQ,fun i => Nat.le_of_lt_succ (ho i),?_,?_⟩
  · rw [← constant_shift]
    exact hkill (block f).subtype (fun _ => rfl) _ (shifted_jet _ _)
  · exact hkill φ hφ v (by rw [hv]; exact (map_smul φ _ _).symm)

theorem ordinary_horizontal (s : ℕ) (φ : block (.ordinary s) →ₗ[K] L)
    (hφ : (connection (.ordinary s)).Horizontal ComplexSeed.ambient φ) :
    ∃ u : ℕ → ℂ, φ (vector (.ordinary s) 0) = ComplexSeed.jet u 0 ∧
      ∃ c : Fin ((s+5)/4) → ℂ,
        ∀ j, u j = ∑ i, c i * (ordinaryCompanion (s+3) i.val j : ℂ) := by
  obtain ⟨n,v,d,Q,hv,hQ,ho,hs,ht⟩ := horizontal_equation _ φ hφ
  change applyOperator Q (shift n (constantSeries (fun j => (ordinary (s+3) j : ℂ)))) = 0 at hs
  rw [Descent.ordinary_seed] at hs
  obtain ⟨w,hw,he⟩ := shifted_kernel (SeedJetCommon.complex_ordinary (s+3) (by omega)).1
    (restoredProductSpace_finrank (s+2)) Q hQ ho n hs _ ht
  obtain ⟨u,rfl,rfl⟩ := unshift he
  rw [shifted_jet] at hv
  exact ⟨u,smul_right_injective L (r := (RatFunc.X : K)^n) (pow_ne_zero n RatFunc.X_ne_zero) hv.symm,
    (ordinary_taylor_iff (s+2) u).mp hw⟩

private theorem signed_shift (n : ℕ) (u : ℕ → ℂ) :
    constantSeries (signed (shifted n u)) =
      (-1 : ℂ)^n • shift (2*n) (constantSeries (signed u)) := by
  funext i
  by_cases hi : i%2 = 0
  · obtain ⟨j,rfl⟩ : ∃ j, i = 2*j := ⟨i/2,by omega⟩
    by_cases hj : n ≤ j
    · rw [Pi.smul_apply,shift,if_pos (by omega),← Nat.mul_sub,constantSeries_apply,
        constantSeries_apply,signed_even,signed_even,shifted,if_pos hj,smul_C,
        smul_eq_mul,← mul_assoc,← pow_add,Nat.add_sub_of_le hj]
    · simp [shift,shifted,signed_even,hj]
  · by_cases hj : 2*n ≤ i
    · simp [shift,signed,hi,hj,show (i-2*n)%2 ≠ 0 by omega]
    · simp [shift,signed,hi,hj]

private theorem lift_solution {d : ℕ} {Q : Fin (d+1) → ℂ[X]} {u : ℕ → ℂ}
    (h : applyOperator Q (constantSeries u) = 0) :
    applyOperator (liftRow Q) (constantSeries (signed u)) = 0 := by
  rw [action_output,← map_zero constantSeries,constantSeries_injective.eq_iff] at h
  have h0 : signed (0 : ℕ → ℂ) = 0 := by funext j; simp [signed]
  rw [action_output,liftRow_output,h,h0,map_zero]

private theorem alternating_unshift {s n : ℕ} {v : ℕ → ℂ} {w : LogSeries ℂ}
    (hw : w ∈ restoredAlternatingProductSpace (s+3))
    (he : shift (2*n) w = constantSeries (signed v)) :
    ∃ u : ℕ → ℂ, v = shifted n u ∧
      constantSeries u ∈ alternatingTaylorDescent (s+3) := by
  let u (j : ℕ) := v (j+n)
  have hv : v = shifted n u := by
    funext j
    rw [shifted]
    split
    · rename_i h
      simp [u,Nat.sub_add_cancel h]
    · have hj := congrFun he (2*j)
      rw [shift,if_neg (by omega),constantSeries_apply,signed_even] at hj
      exact (mul_eq_zero.mp (C_eq_zero.mp hj.symm)).resolve_left
        (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  refine ⟨u,hv,(mem_alternatingTaylorDescent_iff _ _).mpr
    ⟨constantSeries (signed u),?_,logDerivative_constantSeries _,?_,?_⟩⟩
  · rw [hv,signed_shift] at he
    have hw' : w = (-1 : ℂ)^n • constantSeries (signed u) := by
      funext j
      simpa [shift] using congrFun he (j+2*n)
    rw [hw'] at hw
    exact (Submodule.smul_mem_iff _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))).mp hw
  · intro i
    simp [signed]
  · funext j
    change (-1 : ℂ)^j • constantSeries (signed u) (2*j) = _
    rw [constantSeries_apply,constantSeries_apply,signed_even,smul_C,smul_eq_mul,
      ← mul_assoc,← mul_pow]
    simp

theorem alternating_horizontal (s : ℕ) (φ : block (.alternating s) →ₗ[K] L)
    (hφ : (connection (.alternating s)).Horizontal ComplexSeed.ambient φ) :
    ∃ u : ℕ → ℂ, φ (vector (.alternating s) 0) = ComplexSeed.jet u 0 ∧
      ∃ c : Fin ((s+5)/4) → ℂ,
        ∀ j, u j = ∑ i, c i * (alternatingCompanion (s+3) i.val j : ℂ) := by
  obtain ⟨n,v,d,Q,hv,hQ,ho,hs,ht⟩ := horizontal_equation _ φ hφ
  rw [← constant_shift] at hs
  have hl := lift_solution hs
  rw [signed_shift] at hl
  have hp : applyOperator (liftRow Q) (shift (2*n) (SeedJetCommon.seed (s+3) (-1 : ℂ))) = 0 := by
    change SeedPropagation.evaluate (liftRow Q) _ = 0 at hl
    rw [map_smul,smul_eq_zero_iff_right (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))] at hl
    rw [← Descent.signed_seed]
    exact hl
  have ho' (i) : (liftRow Q i).natDegree ≤ (s+3)^2/4 :=
    Nat.le_of_lt_succ (liftRow_bound Q (fun j => Nat.lt_succ_of_le (ho j)) i)
  obtain ⟨w,hw,he⟩ := shifted_kernel (SeedJetCommon.complex_alternating (s+3) (by omega)).1
    (restoredAlternatingProductSpace_finrank (s+2)) _ (liftRow_ne Q hQ) ho' (2*n) hp _
    (lift_solution ht)
  obtain ⟨u,rfl,hu⟩ := alternating_unshift hw he
  rw [shifted_jet] at hv
  exact ⟨u,smul_right_injective L (r := (RatFunc.X : K)^n) (pow_ne_zero n RatFunc.X_ne_zero) hv.symm,
    (alternating_taylor_iff (s+2) u).mp hu⟩

end
end BinomialPowerSums.SeedMixture
