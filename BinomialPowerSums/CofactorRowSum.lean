import BinomialPowerSums.CofactorDivisibilityEvaluation
import BinomialPowerSums.RowSummation

/-! # Summing a polynomial relation among the columns of the centered matrix

Work at an actual row N = v+L. The two averaging terms have equal sums
by reflection. All difference columns sum to zero. The surviving factor
is the same nonzero falling factorial for every shift, so the relation
gives a recurrence including its initial rows.
-/

namespace BinomialPowerSums.Cofactor
open Finset Polynomial RowSummation
noncomputable section

private def atPoint (v k : ℚ) : ℚ[X][X] →+* ℚ :=
  (evalRingHom v).comp (evalRingHom (C k))

private theorem atPoint_C (v k : ℚ) (P : ℚ[X]) :
    atPoint v k (C P) = P.eval v := by simp [atPoint]

private theorem atPoint_X (v k : ℚ) : atPoint v k X = k := by simp [atPoint]

private theorem atPoint_smul (v k : ℚ) (a : ℚ[X]) (P : ℚ[X][X]) :
    atPoint v k (a • P) = a.eval v * atPoint v k P := by
  rw [smul_eq_C_mul, map_mul, atPoint_C]

private theorem atPoint_comp (v k : ℚ) (P Q : ℚ[X][X]) :
    atPoint v k (P.comp Q) = atPoint v (atPoint v k Q) P := by
  change eval v (eval (C k) (P.comp Q)) = eval v (eval (C _) P)
  rw [eval_comp]
  change (evalRingHom v) (eval (eval (C k) Q) P) = (evalRingHom v) (eval (C _) P)
  conv_lhs => rw [← eval₂_at_apply]
  conv_rhs => rw [← eval₂_at_apply]
  have he : (evalRingHom v) (C (atPoint v k Q)) = (evalRingHom v) (eval (C k) Q) := by
    simp [atPoint]
  rw [he]

private def weighted (v N r : ℕ) (s : ℚ) (P : ℚ[X][X]) : ℚ :=
  ∑ k ∈ range (N+1), s^k * (N.choose k : ℚ)^r * atPoint v k P

private theorem weighted_sum {ι : Type*} [Fintype ι] (v N r : ℕ) (s : ℚ)
    (p : ι → ℚ[X]) (P : ι → ℚ[X][X]) :
    weighted v N r s (∑ i, p i • P i) = ∑ i, (p i).eval (v:ℚ) * weighted v N r s (P i) := by
  simp only [weighted, map_sum, mul_sum, atPoint_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ring

private theorem weighted_delta (v N r : ℕ) (s : ℚ) (hr : 0 < r)
    (A ε : ℚ[X]) (hA : A.eval (v:ℚ) = (N:ℚ)) (he : ε.eval (v:ℚ) = s) (P : ℚ[X][X]) :
    weighted v N r s (delta A ε r P) = 0 := by
  let F (k : ℕ) := s^k * ((N.choose k:ℚ) * k)^r * atPoint v k P
  trans ∑ k ∈ range (N+1), (F (k+1) - F k)
  · apply sum_congr rfl
    intro k hk
    have hm : (N.choose (k+1) : ℚ) * ((k+1:ℕ):ℚ) =
        (N.choose k : ℚ) * ((N:ℚ)-k) := by
      rw [← Nat.cast_sub (mem_range_succ_iff.mp hk)]
      exact_mod_cast Nat.choose_succ_right_eq N k
    dsimp only [F]
    rw [hm]
    simp only [delta, map_sub, map_mul, map_pow, atPoint_C, atPoint_X, hA, he,
      atPoint_comp, map_add, map_one, Nat.cast_succ, pow_succ s k, mul_pow]
    ring
  · rw [sum_range_sub]
    simp [F, hr.ne']

private theorem weighted_reflect (v N r : ℕ) (s : ℚ) (hs : s^2 = 1) (hn : s^N = 1)
    (A : ℚ[X]) (hA : A.eval (v:ℚ) = (N:ℚ)) (P : ℚ[X][X]) :
    weighted v N r s (reflect A P) = weighted v N r s P := by
  let f (t : ℚ) := atPoint v (t+(N:ℚ)/2) P
  have h := row_reflect s hs r N f
  rw [hn, one_mul] at h
  simpa only [weighted, reflect, atPoint_comp, map_sub, atPoint_C, atPoint_X, hA,
    row, f, sub_add_cancel, show ∀ k : ℚ, -(k-N/2)+N/2 = (N:ℚ)-k from fun k ↦ by ring]
    using h

private theorem rising_value (v a : ℕ) :
    eval (v:ℚ) (rising (X:ℚ[X]) a) = ((v+a).descFactorial a:ℚ) := by
  rw [rising, eval_prod, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    ← prod_range_reflect (fun i ↦ ((v+a-i : ℕ):ℚ)) a]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [show v+a-(a-1-i) = v+(i+1) by omega, eval_add, eval_X, eval_natCast]
  push_cast
  rfl

private theorem weighted_shift {v L a r : ℕ} (hr : 0 < r) (ha : a ≤ L)
    (s : ℚ) (hs : s^2 = 1) (hn : s^(v+L) = 1) (A : ℚ[X])
    (hA : A.eval (v:ℚ) = ((v+L:ℕ):ℚ)) :
    weighted v (v+L) r s (shiftColumn X A r (L-a) a) =
      ((v+L).descFactorial L : ℚ)^r * raw s r (v+a) := by
  have hf := compressed_falling s hs hr hn (show L-a ≤ v+L by omega)
  rw [compressed_contract s hs r _ hn, show v+L-(L-a) = v+a by omega] at hf
  have hd : ((v+L).descFactorial L : ℚ) =
      ((v+a).descFactorial a : ℚ) * ((v+L).descFactorial (L-a) : ℚ) := by
    have hh := Nat.descFactorial_mul_descFactorial (n:=v+L) (show L-a ≤ L by omega)
    rw [show v+L-(L-a) = v+a by omega, show L-(L-a) = a by omega] at hh
    exact_mod_cast hh.symm
  rw [hd, mul_pow, mul_assoc, ← hf]
  unfold weighted row
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  have he (i : ℕ) : ((v+L:ℕ):ℚ) - k - i =
      (((v+L:ℕ):ℚ) / 2 - i) - ((k:ℚ) - ((v+L:ℕ):ℚ)/2) := by ring
  simp only [shiftColumn, map_pow, map_mul, map_prod, map_sub, atPoint_C, atPoint_X, hA,
    rising_value, eval_natCast, shifted, eval_pow, eval_prod, eval_sub, eval_C, eval_X, he,
    mul_pow]
  ring

private theorem weighted_even (v N r : ℕ) (s : ℚ) (hs : s^2 = 1) (hn : s^N = 1)
    (A d : ℚ[X]) (hA : A.eval (v:ℚ) = (N:ℚ)) (hd : 2*d = 1) (P : ℚ[X][X]) :
    weighted v N r s (d • (P + reflect A P)) = weighted v N r s P := by
  have hd' : 2 * d.eval (v:ℚ) = 1 := by
    simpa using congrArg (eval (v:ℚ)) hd
  have h := weighted_reflect v N r s hs hn A hA P
  calc
    _ = d.eval (v:ℚ) * (weighted v N r s P + weighted v N r s (reflect A P)) := by
      simp only [weighted, atPoint_smul, map_add, mul_add, sum_add_distrib, mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intros <;> ring
    _ = _ := by rw [h]; linear_combination (weighted v N r s P) * hd'

/-- Inclusion of the recurrence columns in the full matrix. -/
def front {m n : ℕ} (hn : m ≤ n) (i : Fin (m+1)) : Fin (n+1) :=
  ⟨i.val, by omega⟩

theorem front_sum {m n : ℕ} (hn : m ≤ n) (f : Fin (n+1) → ℚ)
    (hf : ∀ b, m < b.val → f b = 0) :
    ∑ b, f b = ∑ i, f (front hn i) := by
  let S := univ.filter (fun b : Fin (n+1) ↦ b.val ≤ m)
  have h : ∑ b ∈ S, f b = ∑ b, f b :=
    sum_subset (subset_univ _) (fun i hi hni ↦ hf i (by simp [S] at hni; exact hni))
  rw [← h]
  symm
  refine sum_bij (fun i _ ↦ front hn i) ?_ ?_ ?_ (by intros; rfl)
  · intro i _
    simp [S, front]; omega
  · intro i _ j _ he
    exact Fin.ext (congrArg (fun t : Fin (n+1) ↦ t.val) he)
  · intro b hb
    have := (mem_filter.mp hb).2
    exact ⟨⟨b.val, by omega⟩, mem_univ _, rfl⟩


/-- Exact transfer from the centered columns to the signed binomial row. -/
theorem row_relation {r q m n v : ℕ} (hr : 0 < r) (hn : m ≤ n)
    (c d ε : ℚ[X]) (hc : 2*c = X + ((q*m:ℕ):ℚ[X])) (hd : 2*d = 1)
    (s : ℚ) (hs : s^2 = 1) (hN : s^(v+q*m) = 1) (he : ε.eval (v:ℚ) = s)
    (p : Fin (n+1) → ℚ[X])
    (hp : (∑ b, p b • cofactorColumn X (2*c) ε d r q m 0 (powers c d r q) b) = 0) :
    ∑ i : Fin (m+1), (p (front hn i)).eval (v:ℚ) * raw s r (v+q*i.val) = 0 := by
  let L := q*m
  have hA : (2 * c).eval (v:ℚ) = ((v+L:ℕ):ℚ) := by rw [hc, eval_add, eval_X, eval_natCast, Nat.cast_add]
  have h0 := congrArg (weighted v (v+L) r s) hp
  rw [weighted_sum, front_sum hn] at h0
  · have hfac : ((v+L).descFactorial L : ℚ)^r ≠ 0 := by
      exact pow_ne_zero _ (by exact_mod_cast
        (Nat.descFactorial_pos.mpr (show L ≤ v+L by omega)).ne')
    apply mul_left_cancel₀ hfac
    rw [mul_zero, mul_sum]
    refine Eq.trans ?_ (h0.trans (by simp [weighted]))
    apply sum_congr rfl
    intro i _
    have hi : (front hn i).val ≤ m := by change i.val ≤ m; omega
    have hj : q*i.val ≤ L := Nat.mul_le_mul_left _ hi
    rw [cofactorColumn, if_pos hi]
    simp only [Nat.cast_zero, sub_zero, front]
    rw [weighted_even v _ r s hs hN (2*c) d hA hd,
      weighted_shift hr hj s hs hN (2*c) hA]
    ring
  · intro b hb
    rw [cofactorColumn, if_neg (not_le_of_gt hb), weighted_delta v _ r s hr _ _ hA he, mul_zero]

theorem ordinary_relation {r m n : ℕ} (hr : 0 < r) (hn : m ≤ n)
    (c d : ℚ[X]) (hc : 2*c = X + ((1*m:ℕ):ℚ[X])) (hd : 2*d = 1)
    (p : Fin (n+1) → ℚ[X])
    (hp : (∑ b, p b • cofactorColumn X (2*c) 1 d r 1 m 0 (powers c d r 1) b) = 0)
    (v : ℕ) :
    ∑ i : Fin (m+1), (p (front hn i)).eval (v:ℚ) * (ordinary r (v+i.val):ℚ) = 0 := by
  simpa only [one_mul, raw_one] using row_relation (v:=v) hr hn c d 1 hc hd 1
    (by simp) (by simp) (by simp) p hp

theorem alternating_relation {r m n : ℕ} (hr : 0 < r) (hn : m ≤ n)
    (c d : ℚ[X]) (hc : 2*c = X + ((2*m:ℕ):ℚ[X])) (hd : 2*d = 1)
    (p : Fin (n+1) → ℚ[X])
    (hp : (∑ b, p b • cofactorColumn X (2*c) (-1) d r 2 m 0 (powers c d r 2) b) = 0)
    (v : ℕ) :
    ∑ i : Fin (m+1), (-1:ℚ)^i.val * (p (front hn i)).eval (2*(v:ℚ)) *
      (alternating r (v+i.val):ℚ) = 0 := by
  have h := row_relation (v:=2*v) hr hn c d (-1) hc hd (-1) (by norm_num)
    (by rw [← mul_add, pow_mul]; norm_num) (by simp) p hp
  rw [← mul_zero ((-1:ℚ)^v), ← h, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← raw_neg_one, ← mul_add, pow_add, Nat.cast_mul, Nat.cast_ofNat]
  have hei : (-1:ℚ)^i.val * (-1)^i.val = 1 := by rw [← sq, ← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  linear_combination ((p (front hn i)).eval (2*v:ℚ) * (-1)^v *
    raw (-1) r (2*(v+i.val))) * hei

end
end BinomialPowerSums.Cofactor
