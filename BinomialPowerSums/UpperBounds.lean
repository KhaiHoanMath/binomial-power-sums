import BinomialPowerSums.PolynomialRows
import BinomialPowerSums.RowSpecialization
import BinomialPowerSums.RecurrenceTrimming

/-!
# Polynomial-coefficient recurrences for both binomial families

The generic polynomial certificate is summed over a finite row before its
parameter denominators are cleared. This gives the recurrence bounds at every
exponent and respects the outer sign used for normalized alternating sums.
-/

namespace BinomialPowerSums

noncomputable section

open Finset Filter Polynomial RowSummation Telescoping

/-- A nonzero polynomial relation supported on downward shifts `0,…,m`. -/
def BackwardRelation (u : ℕ → ℚ) (m : ℕ) : Prop :=
  ∃ P : Fin (m+1) → ℚ[X], (∃ i, P i ≠ 0) ∧
    ∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n : ℚ)*u (n-i.val) = 0

private theorem summed_certificate (ε : ℚ) (hε : ε^2=1) (r parity : ℕ) (hr : 0 < r)
    (hp : parity ≤ 1) (hsg : ∀ n : ℕ, ε^((2-parity)*n)=1)
    (hpar : ∀ {n j : ℕ}, 0 < n → j%2=parity → ε^((2-parity)*n-1)*(-1 : ℚ)^j = -1) :
    BackwardRelation (fun n => raw ε r ((2-parity)*n)) (width r parity) := by
  let q := 2-parity
  have hq : 0 < q := by dsimp [q]; omega
  obtain ⟨c,hc,d,hd,hid⟩ := specialized_certificate r parity hr hp
  apply clear_row_denominators (q := q) (r := r) hq c hc (fun n => raw ε r (q*n))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hid
  filter_upwards [eventually_ge_atTop (N+width r parity+1)] with n hn
  have hqn : n ≤ q*n := by simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ q from hq)
  have hpos : 0 < q*n := by omega
  have identity := hN (q*n) (by omega)
  have h := congrArg (compressed ε r (q*n)) identity
  simp only [map_sum, map_smul, smul_eq_mul] at h
  have hleft (i : Fin (width r parity+1)) :
      compressed ε r (q*n) (contract 2 (falling (((q*n : ℕ) : ℚ)/2) r (q*i.val))) =
      ((q*n).descFactorial (q*i.val) : ℚ)^r * raw ε r (q*(n-i.val)) := by
    change compressed ε r (q*n) (contract 2 (shifted (q*n) (q*i.val) r)) = _
    rw [compressed_falling ε hε hr (hsg n) (Nat.mul_le_mul_left q (by have := i.isLt; omega)), Nat.mul_sub]
  have hright (k : ℕ) (hk : k ∈ d.support) :
      compressed ε r (q*n) (contract 2 ((X + C (((q*n : ℕ) : ℚ)/2))^r *
        (X - C (1/2 : ℚ))^(certificateIndex r parity k))) = 0 := by
    have hw : width r parity ≤ k := by
      by_contra! hn
      exact (Finsupp.mem_support_iff.mp hk) (hd k hn)
    exact compressed_symbol ε hε hr _ _ (hsg n) (hpar (by omega : 0 < n) (certificateIndex_spec hp hw).2) hpos
  calc
    _ = ∑ i, atRow (q*n) (c i) * compressed ε r (q*n)
        (contract 2 (falling (((q*n : ℕ) : ℚ)/2) r (q*i.val))) := by simp only [hleft, atRow, mul_assoc, q]
    _ = _ := h
    _ = 0 := sum_eq_zero fun k hk => by rw [hright k hk, mul_zero]

/-- The ordinary sequence admits a nonzero rational polynomial recurrence on
`0,…,⌊(r+1)/2⌋` for every positive exponent. -/
theorem ordinary_backward_relation {r : ℕ} (hr : 0 < r) :
    BackwardRelation (fun n => (ordinary r n : ℚ)) ((r+1)/2) := by
  have h := summed_certificate 1 (by norm_num) r 1 hr (by decide) (fun _ => one_pow _) (by
    intro n j _ hj
    rw [one_pow, one_mul]
    exact (Nat.odd_iff.mpr hj).neg_one_pow)
  simpa [width, raw_one] using h

/-- The normalized alternating sequence admits a nonzero rational polynomial
recurrence on `0,…,⌊r/2⌋`. -/
theorem alternating_backward_relation {r : ℕ} (hr : 0 < r) :
    BackwardRelation (fun n => (alternating r n : ℚ)) (r/2) := by
  have h := summed_certificate (-1) (by norm_num) r 0 hr (by decide) (by
    intro n
    simp [pow_mul]) (by
    intro n j hn hj
    have hodd : Odd (2*n-1) := ⟨n-1, by omega⟩
    have heven : Even j := Nat.even_iff.mpr hj
    simp [hodd.neg_one_pow, heven.neg_one_pow])
  obtain ⟨P,hP,hrec⟩ : BackwardRelation (fun n => raw (-1) r (2*n)) (r/2) := by simpa [width] using h
  let Q (i : Fin (r/2+1)) := C ((-1 : ℚ)^i.val) * P i
  refine ⟨Q, ?_, ?_⟩
  · obtain ⟨i,hi⟩ := hP
    exact ⟨i, mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ (by norm_num))) hi⟩
  · filter_upwards [hrec, eventually_ge_atTop (r/2)] with n hn hmn
    calc
      _ = (-1 : ℚ)^n * (∑ i, (P i).eval (n : ℚ) * raw (-1) r (2*(n-i.val))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hi : i.val ≤ n := by have := i.isLt; omega
        rw [← raw_neg_one]
        simp only [Q, eval_mul, eval_C]
        rw [show (-1 : ℚ)^n = (-1)^i.val * (-1)^(n-i.val) by rw [← pow_add, Nat.add_sub_of_le hi]]
        ring
      _ = 0 := by rw [hn, mul_zero]

/-- The ordinary upper bound in the paper's endpoint-nonzero definition of width. -/
theorem ordinary_order_upper_bound {r : ℕ} (hr : 0 < r) :
    ∃ d ≤ (r+1)/2, HasPolynomialRecurrence (fun n => (ordinary r n : ℚ)) d := by
  obtain ⟨P,hn,h⟩ := ordinary_backward_relation hr
  exact trim_backward _ P hn h

/-- The alternating upper bound for all exponents in the manuscript. -/
theorem alternating_order_upper_bound {r : ℕ} (hr : 2 ≤ r) :
    ∃ d ≤ r/2, HasPolynomialRecurrence (fun n => (alternating r n : ℚ)) d := by
  obtain ⟨P,hn,h⟩ := alternating_backward_relation (show 0 < r by omega)
  exact trim_backward _ P hn h

/-- Rational polynomial coefficients extend to every characteristic-zero field. -/
theorem HasPolynomialRecurrence.of_rational {K : Type*} [Field K] [CharZero K]
    {u : ℕ → ℚ} {d : ℕ} (h : HasPolynomialRecurrence u d) :
    HasPolynomialRecurrence (fun n => (u n : K)) d := by
  obtain ⟨P,h0,hd,N,hr⟩ := h
  let f := Rat.castHom K
  refine ⟨fun j => (P j).map f, Polynomial.map_ne_zero h0, Polynomial.map_ne_zero hd, N, ?_⟩
  intro n hn
  have he (j) : ((P j).map f).eval (n : K) = f ((P j).eval (n : ℚ)) := by
    simpa only [map_natCast] using Polynomial.eval_map_apply (f := f) (p := P j) (n : ℚ)
  simp only [he]
  simpa only [map_sum, map_mul, map_zero, f, Rat.coe_castHom] using congrArg f (hr n hn)

end
end BinomialPowerSums
