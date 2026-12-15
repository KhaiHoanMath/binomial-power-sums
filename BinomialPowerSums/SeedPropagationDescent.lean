import BinomialPowerSums.SeedJetComplex

/-!
# Excluding complex Euler factorizations in the original variable

Substitution of -x² for z sends an Euler monomial zʲ P(δ_z) to
(-1)ʲ x²ʲ P(δ_x/2). It respects the action on every Taylor sequence.
In particular the second factor is transported on the actual output
of the first. Neither factor vanishes, even when its shift-zero
coefficient vanishes. The argument bounds the Euler order independently
of the number of shifts.
-/

namespace BinomialPowerSums.SeedPropagation.Descent

open Polynomial Finset SeedJetCommon SeedFactorialContinuation SeedScalarTaylorContinuation
  SeedScalarCompatibilityContinuation Companions
noncomputable section

variable {K : Type*} [Field K] {d m : ℕ}

/-- The Euler polynomial acts before the shift. -/
def output (P : Fin (d+1) → K[X]) (u : ℕ → K) (n : ℕ) : K :=
  ∑ i, if i.val ≤ n then (P i).eval ((n-i.val : ℕ) : K) * u (n-i.val) else 0

theorem action_output (P : Fin (d+1) → K[X]) (u : ℕ → K) :
    applyOperator P (constantSeries u) = constantSeries (output P u) := by
  funext n
  rw [constantSeries_apply, output, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [shift]
  by_cases hi : i.val ≤ n
  · rw [if_pos hi, if_pos hi, eulerAction, constantSeries_apply, action_constant,
      coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]
  · rw [if_neg hi, if_neg hi, map_zero]

def signed (u : ℕ → K) (n : ℕ) : K :=
  if n % 2 = 0 then (-1 : K)^(n/2) * u (n/2) else 0

theorem signed_even (u : ℕ → K) (n : ℕ) : signed u (2*n) = (-1 : K)^n * u n := by
  rw [signed, if_pos (by omega), show 2*n/2=n by omega]

private def twice (i : Fin (d+1)) : Fin (2*d+1) :=
  ⟨2*i.val, by have := i.isLt; omega⟩

private theorem twice_injective (d : ℕ) : Function.Injective (@twice d) := by
  intro i j h
  have he : 2*i.val=2*j.val := congrArg Fin.val h
  exact Fin.ext (by omega)

def liftRow (P : Fin (d+1) → K[X]) (k : Fin (2*d+1)) : K[X] :=
  if k.val%2=0 then C ((-1 : K)^(k.val/2)) *
    (P ⟨k.val/2, by have := k.isLt; omega⟩).comp (C (1/2)*X) else 0

private theorem liftRow_twice (P : Fin (d+1) → K[X]) (i : Fin (d+1)) :
    liftRow P (twice i) = C ((-1 : K)^i.val) * (P i).comp (C (1/2)*X) := by
  unfold liftRow
  have he : (twice i).val%2=0 := by dsimp [twice]; omega
  have hv : (twice i).val/2=i.val := by dsimp [twice]; omega
  rw [if_pos he]
  simp only [hv, Fin.eta]

theorem liftRow_bound (P : Fin (d+1) → K[X]) (hp : ∀ i, (P i).natDegree < m)
    (k : Fin (2*d+1)) : (liftRow P k).natDegree < m := by
  unfold liftRow
  split
  · apply lt_of_le_of_lt (natDegree_mul_le ..)
    rw [natDegree_C, zero_add]
    apply lt_of_le_of_lt natDegree_comp_le
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (natDegree_mul_le ..))
    simpa using hp ⟨k.val/2, by have := k.isLt; omega⟩
  · exact (natDegree_zero.trans_le (Nat.zero_le _)).trans_lt (hp 0)

variable [CharZero K]

theorem liftRow_ne (P : Fin (d+1) → K[X]) (hp : P ≠ 0) : liftRow P ≠ 0 := by
  intro h
  apply hp
  funext i
  have he := congrFun h (twice i)
  rw [liftRow_twice, Pi.zero_apply] at he
  have hz := (mul_eq_zero.mp he).resolve_left
    (C_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  have hh := congrArg (fun f : K[X] => f.comp (C 2*X)) hz
  have hc : (C (1/2)*X : K[X]).comp (C 2*X) = X := by
    rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul]
    norm_num
  simpa only [comp_assoc, hc, comp_X, zero_comp, Pi.zero_apply] using hh

theorem liftRow_output (P : Fin (d+1) → K[X]) (u : ℕ → K) :
    output (liftRow P) (signed u) = signed (output P u) := by
  funext n
  have he : output (liftRow P) (signed u) n =
      ∑ i : Fin (d+1), if 2*i.val ≤ n then
        (C ((-1 : K)^i.val) * (P i).comp (C (1/2)*X)).eval ((n-2*i.val : ℕ) : K) *
          signed u (n-2*i.val) else 0 := by
    unfold output
    symm
    apply Fintype.sum_of_injective twice (twice_injective d)
    · intro k hk
      have ho : k.val%2 ≠ 0 := by
        intro h
        apply hk
        exact ⟨⟨k.val/2, by have := k.isLt; omega⟩, Fin.ext (by dsimp [twice]; omega)⟩
      simp [liftRow, ho]
    · intro i
      simp only [liftRow_twice]
      rfl
  rw [he]
  by_cases hn : n%2=0
  · obtain ⟨a,rfl⟩ : ∃ a, n=2*a := ⟨n/2, by omega⟩
    rw [signed_even, output, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val ≤ a
    · rw [if_pos (by omega), if_pos hi, ← Nat.mul_sub, signed_even, eval_mul, eval_C,
        eval_comp, eval_mul, eval_C, eval_X, Nat.cast_mul, Nat.cast_ofNat]
      have heval (t : K) : (1/2 : K)*(2*t) = t := by ring
      rw [heval]
      have hs : (-1 : K)^i.val * (-1 : K)^(a-i.val) = (-1 : K)^a := by
        rw [← pow_add, Nat.add_sub_of_le hi]
      calc
        _ = ((-1 : K)^i.val * (-1 : K)^(a-i.val)) *
            ((P i).eval ((a-i.val : ℕ) : K) * u (a-i.val)) := by ring
        _ = _ := by rw [hs]
    · rw [if_neg (by omega), if_neg hi, mul_zero]
  · rw [show signed (output P u) n=0 from if_neg hn]
    refine Finset.sum_eq_zero fun i _ => ?_
    split
    · rw [signed, if_neg (by omega), mul_zero]
    · rfl

theorem descend {u : ℕ → K} (h : NoFactorization (constantSeries (signed u)) m) :
    NoFactorization (constantSeries u) m := by
  intro e d Q P hQ hP hq hp hz
  apply h (liftRow Q) (liftRow P) (liftRow_ne Q hQ) (liftRow_ne P hP)
    (liftRow_bound Q hq) (liftRow_bound P hp)
  rw [action_output, action_output, ← map_zero constantSeries, constantSeries_injective.eq_iff] at hz
  rw [action_output, liftRow_output, action_output, liftRow_output, hz]
  have hzero : signed (0 : ℕ → K) = 0 := by funext n; simp [signed]
  rw [hzero, map_zero]

theorem signed_seed (r : ℕ) :
    constantSeries (signed (fun n => (alternating r n : K))) = seed r (-1 : K) := by
  funext n
  by_cases hn : n%2=0
  · obtain ⟨a,rfl⟩ : ∃ a, n=2*a := ⟨n/2, by omega⟩
    have h := restore_alternating_primitive (K := K) r 0 a
    simp only [Nat.mul_zero, alternatingCompanion_zero, Rat.cast_intCast] at h
    have hs : (-1 : K)^a * (-1 : K)^a = 1 := by rw [← mul_pow]; simp
    rw [constantSeries_apply, signed_even, ← smul_eq_mul, ← smul_C, ← h,
      smul_smul, hs, one_smul]
    rfl
  · obtain ⟨a,rfl⟩ : ∃ a, n=2*a+1 := ⟨n/2, by omega⟩
    rw [constantSeries_apply, signed, if_neg hn, map_zero]
    exact (even_primitive_mem_evenXSpace (K := K) r 0 a).symm

theorem ordinary_seed (r : ℕ) :
    constantSeries (fun n => (ordinary r n : K)) = seed r (1 : K) := by
  funext n
  simpa only [constantSeries_apply, seed, Nat.mul_zero, ordinaryCompanion_zero, Rat.cast_natCast]
    using (restore_ordinary_primitive (K := K) r 0 n).symm

/-- Exclusion for the original ordinary series over complex coefficients. -/
theorem complex_ordinary_series (r : ℕ) (hr : 2 ≤ r) :
    NoFactorization (constantSeries (fun n => (ordinary r n : ℂ))) ((r+1)^2/8) := by
  rw [ordinary_seed]
  exact (complex_ordinary r hr).2

/-- Exclusion for the normalized alternating series in its original variable. -/
theorem complex_alternating_series (r : ℕ) (hr : 2 ≤ r) :
    NoFactorization (constantSeries (fun n => (alternating r n : ℂ))) (r^2/4) := by
  apply descend
  rw [signed_seed]
  exact (complex_alternating r hr).2

end
end BinomialPowerSums.SeedPropagation.Descent
