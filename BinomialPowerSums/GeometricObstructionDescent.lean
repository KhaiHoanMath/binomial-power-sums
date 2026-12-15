import BinomialPowerSums.GeometricObstructionIndicialSeeds

/-! # Descent of the alternating logarithmic solution

The projection to even powers commutes with an operator pulled back
under z = −x², provided each surviving logarithm is divided by two.
-/

namespace BinomialPowerSums.GeometricObstruction

open Polynomial SeedFactorialContinuation SeedEulerTransfer SeedSharp
open SeedRestoredTaylorContinuation
noncomputable section

variable {d : ℕ}

private def half : ℚ[X] := C (1/2) * X

private theorem half_action (q p : ℚ[X]) :
    action q (p.comp half) = (action (q.comp half) p).comp half := by
  induction q using Polynomial.induction_on with
  | C a => simp [smul_comp]
  | add a b ha hb => simp only [action_add,ha,hb,add_comp]
  | monomial n a ih =>
    rw [pow_succ',← mul_assoc,mul_comm (C a) X,mul_assoc,action_mul,action_X,
      ih,derivative_comp,mul_comp X,X_comp,action_mul]
    have hd : derivative half = C (1/2) := by simp [half]
    have hh (p : ℚ[X]) : action half p = C (1/2) * derivative p := by
      rw [half,action_mul,action_C,action_X,smul_eq_C_mul]
    simp only [hd,hh,C_mul_comp]

private def descend (f : LogSeries ℚ) : LogSeries ℚ :=
  fun n => (-1:ℚ)^n • (f (2*n)).comp half

private theorem projection_derivative (f : LogSeries ℚ) (k n : ℕ) :
    derivative^[k] (descend f n) = ((-1:ℚ)^n * (1/2)^k) •
      (derivative^[k] (f (2*n))).comp half := by
  induction k with
  | zero => simp [descend]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,map_smul,derivative_comp,
      show derivative half = C (1/2) by simp [half],← smul_eq_C_mul,smul_smul,
      Function.iterate_succ_apply',pow_succ,mul_assoc]

private def evenIndex (i : Fin (d+1)) : Fin (2*d+1) := ⟨2*i.val,by omega⟩

private theorem double_even (Q : Fin (d+1) → ℚ[X]) (i : Fin (d+1)) :
    double Q (evenIndex i) = C ((-1:ℚ)^i.val) * (Q i).comp half := by
  unfold double
  rw [if_pos (by simp [evenIndex])]
  simp [evenIndex,half]

private theorem descend_apply (Q : Fin (d+1) → ℚ[X]) (f : LogSeries ℚ) :
    applyOperator Q (descend f) = descend (applyOperator (double Q) f) := by
  funext n
  unfold descend applyOperator
  rw [Polynomial.sum_comp,Finset.smul_sum]
  apply Fintype.sum_of_injective evenIndex
  · intro i j h
    have hh := congrArg Fin.val h
    dsimp [evenIndex] at hh
    exact Fin.ext (by omega)
  · intro k hk
    have ho : k.val%2 ≠ 0 := by
      intro he
      exact hk ⟨⟨k.val/2,by omega⟩,Fin.ext (by dsimp [evenIndex]; omega)⟩
    simp [SeedFactorialContinuation.shift,double,ho,eulerAction,action]
  · intro i
    have hi : (evenIndex i).val = 2*i.val := rfl
    by_cases hn : i.val ≤ n
    · rw [SeedFactorialContinuation.shift,SeedFactorialContinuation.shift,
        if_pos hn,hi,if_pos (by omega : 2*i.val ≤ 2*n),← Nat.mul_sub,double_even]
      have hh : half.comp (X + C (((2*(n-i.val)) : ℕ):ℚ)) =
          (X+C ((n-i.val:ℕ):ℚ)).comp half := by
        simp only [half,mul_comp,C_comp,X_comp,add_comp,Nat.cast_mul,Nat.cast_ofNat,
          map_mul,map_ofNat]
        have hu : C (1/2:ℚ) * (2 : ℚ[X]) = 1 := by
          rw [← map_ofNat (C : ℚ →+* ℚ[X]),← map_mul]
          norm_num
        linear_combination C (((n-i.val : ℕ):ℚ)) * hu
      have hsign : (-1:ℚ)^n = (-1:ℚ)^i.val * (-1:ℚ)^(n-i.val) := by
        rw [← pow_add,Nat.add_sub_of_le hn]
      simp only [eulerAction,map_smul,half_action,mul_comp,C_comp,comp_assoc,hh,action_mul,
        action_C,smul_comp,smul_smul]
      rw [hsign,mul_right_comm,← mul_pow]
      norm_num
    · simp [SeedFactorialContinuation.shift,hi,hn,show ¬ 2*i.val ≤ 2*n by omega]

private theorem double_input {Q : Fin (d+1) → ℚ[X]} {u : ℕ → ℚ}
    (h : applyOperator Q (constantSeries u) = 0) :
    applyOperator (double Q) (evenInput u) = 0 := by
  let P := fun i : Fin (d+1) => (Q i).comp (X-C (i.val:ℚ))
  have h1 : translate P = Q := by
    funext i
    simp [translate,P,comp_assoc]
  have h2 : translate (double P) = double Q := by
    funext k
    by_cases hk : k.val%2 = 0
    · obtain ⟨i,hi⟩ : ∃ i : Fin (d+1), evenIndex i = k :=
        ⟨⟨k.val/2,by omega⟩,Fin.ext (by dsimp [evenIndex]; omega)⟩
      subst k
      have he : (X-C (i.val:ℚ)).comp (half.comp (X+C ((evenIndex i).val:ℚ))) = half := by
        rw [sub_comp,X_comp,C_comp,half,mul_comp,C_comp,X_comp,mul_add,← map_mul,
          show (1/2:ℚ)*((evenIndex i).val:ℚ) = i.val by
            dsimp [evenIndex]; rw [Nat.cast_mul,Nat.cast_ofNat]; ring,
          add_sub_cancel_right]
      simp only [translate,double_even,P,mul_comp,C_comp,comp_assoc,he]
    · simp [translate,double,hk]
  rw [← h1] at h
  rw [← h2]
  exact (translate_iff _ _).mp ((double_iff _ _).mp ((translate_iff _ _).mpr h))

/-- The logarithmic solution descends to the alternating variable,
retaining its degree and a nonzero highest coefficient already at zero. -/
theorem alternating_long_solution {s : ℕ} (hs : 0 < s) {Q : Fin (d+1) → ℚ[X]}
    (h : applyOperator Q (constantSeries (fun n => (alternating (s+1) n : ℚ))) = 0) :
    ∃ f, applyOperator Q f = 0 ∧ derivative^[s-1] (f 0) ≠ 0 ∧
      ∀ n, derivative^[s] (f n) = 0 := by
  have h0 := double_input h
  rw [alternating_input] at h0
  obtain ⟨f,c,hc,hf,hc0,hf0⟩ := longest_solution hs (by norm_num) h0
  refine ⟨descend f,?_,?_,fun n => ?_⟩
  · rw [descend_apply,hf]
    funext n
    simp [descend]
  · have he : evenInput (fun n => (alternating (s+1) n : ℚ)) (2*0) = 1 := by
      rw [evenInput_even]
      simp [alternating]
    rw [projection_derivative,← iterate_logDerivative_apply,hc0,← alternating_input,
      Pi.smul_apply,he,smul_comp,one_comp]
    exact smul_ne_zero (by simp) (smul_ne_zero hc one_ne_zero)
  · rw [projection_derivative,← iterate_logDerivative_apply,hf0,Pi.zero_apply,zero_comp,smul_zero]

end
end BinomialPowerSums.GeometricObstruction
