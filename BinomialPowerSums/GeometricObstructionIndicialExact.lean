import BinomialPowerSums.GeometricObstructionIndicialSeeds

/-! # Exact multiplicity of the zero indicial root

On attaining the sharp seed order, no larger zero multiplicity is
possible. The restored tensor images have logarithmic degree at most
r−2, whereas every indicial coordinate is freely prescribable.
-/

namespace BinomialPowerSums.SeedSharp

open Polynomial TensorChains SeedFactorialContinuation SeedBesselTensorContinuation
  SeedBesselProductContinuation SeedBesselBasisContinuation
  SeedOrdinaryProductRankContinuation SeedAlternatingProductRankContinuation
  SeedIndicialBound DifferentialBound
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {s d m : ℕ} {ε : ℚ} {Q : Fin (d+1) → ℚ[X]}

private theorem lower_vanish (v : Space ℚ (s+1)) (k : ℕ) (a b : Fin (s+1))
    (h : 2*s < k+a.val+b.val) : (lower ℚ (s+1) ^ k) v a b = 0 := by
  induction k generalizing a b with
  | zero => omega
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,lower_apply]
    split <;> split
    · rw [ih _ _ (by simp; omega),ih _ _ (by simp; omega),add_zero]
    · rw [ih _ _ (by simp; omega),add_zero]
    · rw [ih _ _ (by simp; omega),add_zero]
    · rw [add_zero]

/-- Uniform log-degree bound on the restored tensor product, with
no condition on the tensor or the sign. -/
theorem restored_log_bound (v : Space ℚ (s+1)) (ε : ℚ) :
    logDerivative^[s] (restore (s+1) (logDerivative^[s+1] (productMap (s+1) ε v))) = 0 := by
  have hm : Function.Commute (restore (K := ℚ) (s+1)) logDerivative :=
    restore_logDerivative _
  rw [← hm.iterate_right,← Function.iterate_add_apply,productMap_iterate]
  have hv : (lower ℚ (s+1) ^ (s+(s+1))) v = 0 := by
    funext a b
    exact lower_vanish v _ _ _ (by omega)
  rw [hv,map_zero]
  exact (restoreLinear (s+1)).map_zero

private theorem exact_root (hs : 0 < s) (hε : ε*ε = 1)
    (h : applyOperator Q (restore (s+1) (primitive (s+1) ε 0)) = 0)
    (hne : Q 0 ≠ 0) (ho : ∀ i, (Q i).natDegree ≤ m)
    {W : Submodule ℚ (LogSeries ℚ)} (hw : W ≤ solutionSpace Q)
    (hd : Module.finrank ℚ W = m)
    (hv : ∀ f ∈ W, logDerivative^[s] f = 0) :
    rootMultiplicity 0 (Q 0) = s := by
  have he := SeedIndicialBound.eq_of_le (fun hq => hne (congrFun hq 0)) ho hw hd
  apply le_antisymm
  · rw [he] at hd hv
    have hz (f : LogSeries ℚ) (hf : f ∈ solutionSpace Q) : (f 0).coeff s = 0 := by
      have hder : derivative^[s] (f 0) = 0 := by
        rw [← iterate_logDerivative_apply,hv _ hf]
        rfl
      rcases (iterate_derivative_zero_iff _ _).mp hder with he'|hlt
      · rw [he',coeff_zero]
      · exact coeff_eq_zero_of_natDegree_lt hlt
    simpa only [Nat.cast_zero] using multiplicity_le_of_full hne (ho 0) hd.symm.le hz
  · rw [le_rootMultiplicity_iff hne,map_zero,sub_zero]
    exact indicial_divisibility hs hε h

theorem ordinary_root_exact (hs : 0 < s)
    (h : applyOperator Q (restore (s+1) (primitive (s+1) (1:ℚ) 0)) = 0)
    (hne : Q 0 ≠ 0) (ho : ∀ i, (Q i).natDegree ≤ (s+2)^2/8) :
    rootMultiplicity 0 (Q 0) = s := by
  apply exact_root hs (by norm_num) h hne ho (ordinary_inclusion hs Q h)
    (restoredProductSpace_finrank s)
  intro f hf
  obtain ⟨v,_,rfl⟩ := (mem_restoredProductSpace_iff _ _).mp hf
  exact restored_log_bound v _

theorem alternating_root_exact (hs : 0 < s)
    (h : applyOperator Q (restore (s+1) (primitive (s+1) (-1:ℚ) 0)) = 0)
    (hne : Q 0 ≠ 0) (ho : ∀ i, (Q i).natDegree ≤ (s+1)^2/4) :
    rootMultiplicity 0 (Q 0) = s := by
  apply exact_root hs (by norm_num) h hne ho (alternating_inclusion hs Q h)
    (restoredAlternatingProductSpace_finrank s)
  intro f hf
  obtain ⟨v,rfl⟩ := (mem_restoredAlternatingProductSpace_iff _ _).mp hf
  exact restored_log_bound v _

open SeedEulerTransfer

/-- In an ordinary Euler recurrence of the sharp order, the first
symbol, when nonzero, has zero as a root of exact multiplicity r−1. -/
theorem ordinary_indicial_exact {r : ℕ} (hr : 2 ≤ r)
    (he : EulerEquation Q (fun n => (ordinary r n : ℚ))) (hne : Q 0 ≠ 0)
    (ho : ∀ i, (Q i).natDegree ≤ (r+1)^2/8) :
    rootMultiplicity 0 (Q 0) = r-1 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have h := (translate_iff Q _).mp he
  rw [ordinary_input] at h
  have hn : translate Q 0 ≠ 0 := by simpa [translate] using hne
  simpa [translate] using ordinary_root_exact (by omega : 0 < s) h hn (translate_bound Q ho)

/-- The normalized alternating recurrence has the same exact
multiplicity in the original variable. -/
theorem alternating_indicial_exact {r : ℕ} (hr : 2 ≤ r)
    (he : EulerEquation Q (fun n => (alternating r n : ℚ))) (hne : Q 0 ≠ 0)
    (ho : ∀ i, (Q i).natDegree ≤ r^2/4) :
    rootMultiplicity 0 (Q 0) = r-1 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have h := (translate_iff (double Q) _).mp ((double_iff Q _).mp he)
  change applyOperator _ (evenInput _) = 0 at h
  rw [alternating_input] at h
  have ht : translate (double Q) 0 = (Q 0).comp (C (1/2)*X) := by simp [translate,double]
  have hn : translate (double Q) 0 ≠ 0 := by
    rw [ht]
    intro hz
    have hc := congrArg (fun p : ℚ[X] => p.comp (C 2*X)) hz
    have hx : (C (1/2)*X : ℚ[X]).comp (C 2*X) = X := by
      rw [mul_comp,C_comp,X_comp,← mul_assoc,← map_mul]
      norm_num
    exact hne (by simpa only [comp_assoc,hx,comp_X,zero_comp] using hc)
  have hb (k : Fin (2*d+1)) : (double Q k).natDegree ≤ (s+1)^2/4 := by
    unfold double
    split
    · apply (natDegree_mul_le ..).trans
      rw [natDegree_C,zero_add]
      exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ (natDegree_mul_le ..)).trans
        (by simpa using ho ⟨k.val/2,by omega⟩))
    · simp
  have hx := alternating_root_exact (by omega : 0 < s) h hn (translate_bound _ hb)
  have hc : rootMultiplicity 0 ((Q 0).comp (C (1/2)*X)) = rootMultiplicity 0 (Q 0) := by
    simpa using rootMultiplicity_comp_C_mul_X_add_C (Q 0) (1/2) 0 0
      (isUnit_iff_ne_zero.mpr (by norm_num))
  rwa [ht,hc] at hx

end
end BinomialPowerSums.SeedSharp
