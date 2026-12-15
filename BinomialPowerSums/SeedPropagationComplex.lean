import BinomialPowerSums.GeometricObstructionIndicialPropagation
import BinomialPowerSums.SeedPropagationComplexRows

/-!
# Propagation from any nonzero scalar solution over the complex numbers

Realifying the entire polynomial relation space permits arbitrary complex
coefficients in both the operator and the two solution columns. The same
two wrap steps detect the two real coordinates at the origin.
-/

namespace BinomialPowerSums.SeedPropagation.Pair

open Matrix Polynomial Finset SeedFactorialContinuation SeedJetEvaluation
open Realification (dup pre dup_mulVec join_apply ofR_C)
noncomputable section

variable {s : ℕ} {η : ℝ} {H : Index s → LogSeries ℂ}

theorem complex_detect (hs : 0 < s) (hη : η * η = 1)
    (h : Stable ((raise s η).map Complex.ofRealHom) ((wrap s η).map Complex.ofRealHom)
      (relations H)) (h₀ : H (0,0) ≠ 0)
    (b : Bool) (c : Index s × Bool → ℝ) (hc : (fun i => C (c i)) ∈ pre (relations H)) :
    c ((0,0),b) = 0 := by
  have hrel := (Realification.stable h).constant_shifts (Realification.grading (grading hs η))
    (Realification.normal (normal s η hη))
  let A := dup (raise s η)
  let B := dup (wrap s η)
  have ha (n : ℕ) : (fun i => C ((A.mulVec^[n] c) i)) ∈ pre (relations H) := by
    induction n with
    | zero => exact hc
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hrel _ ih).1
  have hei (n : ℕ) (t : Bool) : (fun i => (A.mulVec^[n] c) (i,t)) =
      (raise s η).mulVec^[n] (fun i => c (i,t)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      exact dup_mulVec _ _ _ _
  let v := A.mulVec^[2*s] c
  let u (t : Bool) := 2 * η * v ((Fin.last s,Fin.last s),t)
  have he (i : Index s) (t : Bool) :
      (B *ᵥ (B *ᵥ v)) (i,t) = (Pi.single (0,0) (u t) : Index s → ℝ) i := by
    simp only [B, dup_mulVec, wrap_twice hs, u]
  have hw := (hrel _ (hrel _ (ha (2*s))).2).2
  have hval : ((u true : ℂ) + Complex.I * (u false : ℂ)) • H (0,0) = 0 := by
    change (∑ i, act (Realification.join (fun j => C ((B *ᵥ (B *ᵥ v)) j)) i) (H i)) = 0 at hw
    rw [Finset.sum_eq_single (0,0)] at hw
    · simpa only [join_apply, he, Pi.single_eq_same, ofR_C, ← map_mul, ← map_add, act_C] using hw
    · intro i _ hi
      simp [join_apply, he, Pi.single_eq_of_ne hi]
    · simp
  have hu := (smul_eq_zero.mp hval).resolve_right h₀
  have huz : u b = 0 := by
    cases b
    · simpa using congrArg Complex.im hu
    · simpa using congrArg Complex.re hu
  obtain ⟨m, hm, hm'⟩ := raise_paths η (fun i => c (i,b)) (2*s) (Fin.last s) (Fin.last s)
    (by rw [Fin.val_last, two_mul])
  have hv : v ((Fin.last s,Fin.last s),b) = (m : ℝ) * c ((0,0),b) :=
    (congrFun (hei (2*s) b) _).trans hm'
  have hη' : η ≠ 0 := by intro hz; simp [hz] at hη
  unfold u at huz
  rw [hv] at huz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp huz).resolve_left
    (mul_ne_zero two_ne_zero hη'))).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

theorem complex_propagate {d : ℕ} {ε : ℂ} {G : Index s → LogSeries ℂ}
    (hs : 0 < s) (hε : ε*ε=1) (h : Horizontal (raise s ε) (wrap s ε) H)
    (h₀ : H (0,0) ≠ 0) (Q : Fin (d+1) → ℂ[X]) (hp : applyOperator Q (H (0,0)) = 0)
    (hG : Horizontal (raise s ε) (wrap s ε) G) : applyOperator Q (G (0,0)) = 0 := by
  obtain ⟨a, ha, he⟩ : ∃ a : ℝ, a*a=1 ∧ (a : ℂ) = ε := by
    rcases mul_self_eq_one_iff.mp hε with hh | hh
    · exact ⟨1, by simp, by simp [hh]⟩
    · exact ⟨-1, by simp, by simp [hh]⟩
  have hA : (raise s a).map Complex.ofRealHom = raise s ε := by
    ext ⟨i,j⟩ k
    simp only [Matrix.map_apply, raise_apply]
    split_ifs <;> simp
  have hB : (wrap s a).map Complex.ofRealHom = wrap s ε := by
    ext ⟨i,j⟩ k
    simp only [Matrix.map_apply, wrap_apply]
    split_ifs <;> simp [he]
  have hr := h.stable
  rw [← hA, ← hB] at hr
  have hz := Realification.operatorRow_zero hr (grading hs a) (normal s a ha)
    (0,0) (complex_detect hs ha hr h₀) Q
  rw [hA, hB] at hz
  rw [← hG.operator, hz ((h.operator _ _).trans hp), map_zero]

end
end BinomialPowerSums.SeedPropagation.Pair
