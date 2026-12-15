import BinomialPowerSums.SeedJordanKernel

/-!
# Uniform bounds on the logarithmic degree

A single polynomial in the logarithm over the Laurent field represents
a formal Taylor-logarithmic solution exactly when its logarithmic degree
is uniformly bounded in the series index. For both restored spaces
the bound is at most `r - 2`.
-/

namespace BinomialPowerSums.SeedJordan

open Polynomial TensorChains SeedChainKernelContinuation SeedLowerImageContinuation
  SeedFactorialContinuation SeedBesselTensorContinuation SeedScalarProductRankContinuation
  SeedScalarTaylorContinuation SeedJetEvaluation
noncomputable section

variable {r : ℕ} {f g : LogSeries ℂ}

/-- Uniform boundedness in the logarithmic variable. -/
def Bounded (f : LogSeries ℂ) : Prop := ∃ k : ℕ, ∀ n i, k ≤ i → (f n).coeff i = 0

theorem bounded_zero : Bounded 0 := ⟨0, by simp⟩

theorem Bounded.add (hf : Bounded f) (hg : Bounded g) : Bounded (f+g) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨max k l,fun n i hi => by
    rw [Pi.add_apply, coeff_add, hk _ _ (by omega), hl _ _ (by omega), add_zero]⟩

theorem Bounded.smul (hf : Bounded f) (a : ℂ) : Bounded (a • f) := by
  obtain ⟨k,hk⟩ := hf
  exact ⟨k,fun n i hi => by rw [Pi.smul_apply, coeff_smul, hk n i hi, smul_zero]⟩

theorem Bounded.sum {ι : Type*} (s : Finset ι) {v : ι → LogSeries ℂ}
    (hv : ∀ i ∈ s, Bounded (v i)) : Bounded (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact bounded_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hv i (Finset.mem_insert_self _ _)).add (ih fun j hj =>
      hv _ (Finset.mem_insert_of_mem hj))

theorem Bounded.move (hf : Bounded f) : Bounded (move f) := by
  obtain ⟨k,hk⟩ := hf
  refine ⟨k,fun n i hi => ?_⟩
  change (shift 1 f n).coeff i = 0
  unfold shift
  split
  · exact hk _ _ hi
  · exact coeff_zero _

theorem Bounded.delta (hf : Bounded f) : Bounded (delta f) := by
  obtain ⟨k,hk⟩ := hf
  refine ⟨k,fun n i hi => ?_⟩
  change (eulerAction X f n).coeff i = 0
  simp only [eulerAction, X_comp, action_add, action_X, action_C, coeff_add, coeff_derivative,
    coeff_smul, hk n i hi, hk n (i+1) (by omega), smul_zero, zero_mul, add_zero]

theorem Bounded.turn (hf : Bounded f) (a c : ℂ) : Bounded (turn a c f) := by
  obtain ⟨k,hk⟩ := hf
  refine ⟨k+1,fun n i hi => ?_⟩
  rw [turn_apply, coeff_smul, ← taylor_apply]
  have hd : (f n).natDegree ≤ k :=
    natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => hk n j hj.le)
  rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega), smul_zero]

theorem bounded_constant (u : ℕ → ℂ) : Bounded (constantSeries u) := by
  exact ⟨1, fun n i hi => by simp [coeff_C, show i ≠ 0 by omega]⟩

private theorem degree_restored (h : Fin r → ℕ) (hh : ∀ j, h j ≤ r-1)
    (hl : ∀ j, h j ≤ len j) (ε : ℂ)
    (hf : f ∈ (Submodule.span ℂ (Set.range (vectors ℂ h))).map (restoredMap r ε))
    (n i : ℕ) (hi : r-1 ≤ i) : (f n).coeff i = 0 := by
  obtain ⟨v,hv,rfl⟩ := hf
  have hz : (logLinear ^ (r-1)) (restoredMap r ε v) = 0 := by
    rw [restored_power]
    have hc : Submodule.span ℂ (Set.range (vectors ℂ h)) ≤ (lower ℂ r ^ (r-1)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact lower_chain_zero ℂ _ _ _ (j.2.isLt.trans_le (hl _)) (j.2.isLt.trans_le (hh _))
    rw [LinearMap.mem_ker.mp (hc hv), map_zero]
  have ht : derivative^[r-1] (restoredMap r ε v n) = 0 := by
    rw [← iterate_logDerivative_apply]
    rw [Module.End.pow_apply] at hz
    exact congrFun hz n
  rcases (iterate_derivative_zero_iff _ _).mp ht with hzero | hdeg
  · rw [hzero, coeff_zero]
  · exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_le hi)

theorem degree_ordinary (_hr : 2 ≤ r) (hf : f ∈ restoredProductSpace r)
    (n i : ℕ) (hi : r-1 ≤ i) : (f n).coeff i = 0 := by
  rw [restoredProductSpace, symmetric_power_eq_chainSpan] at hf
  apply degree_restored _ _ (symmetricRemaining_le r) 1 hf n i hi
  intro j
  rw [← ordinaryHeight_eq]
  unfold ordinaryHeight
  split <;> omega

theorem degree_alternating (_hr : 2 ≤ r) (hf : f ∈ restoredAlternatingProductSpace r)
    (n i : ℕ) (hi : r-1 ≤ i) : (f n).coeff i = 0 := by
  rw [restoredAlternatingProductSpace, range_power_eq_chain_span] at hf
  apply degree_restored _ _ (fun _ => Nat.sub_le _ _) (-1) hf n i hi
  intro j
  unfold len
  omega


theorem bounded_ordinary (hr : 2 ≤ r) (hf : f ∈ restoredProductSpace r) : Bounded f :=
  ⟨r-1, degree_ordinary hr hf⟩

theorem bounded_alternating (hr : 2 ≤ r) (hf : f ∈ restoredAlternatingProductSpace r) : Bounded f :=
  ⟨r-1, degree_alternating hr hf⟩

end
end BinomialPowerSums.SeedJordan
