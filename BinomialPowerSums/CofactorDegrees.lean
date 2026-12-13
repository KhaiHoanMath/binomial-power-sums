import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import BinomialPowerSums.ChainDimensions
import BinomialPowerSums.CofactorDivisibilityParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # The cofactor degree calculation in Appendix A

All sums use `M = L - j`, counting from the last row backwards. We evaluate
the sum of local exponents and account for the positive parts of the
lengths after applying the r-th power of the lowering map.
-/

namespace BinomialPowerSums.Cofactor

open Finset

/-- After cutting off the first chains, the lengths in the tail decrease
by four. Their sum is a triangular number, for either parity. -/
theorem chain_tail (n : ℕ) :
    2 * ∑ i ∈ range ((n+1)/2), (2*n - 1 - 4*i) = n * (n+1) := by
  match n with
  | 0 => decide
  | 1 => decide
  | n+2 =>
    rw [show (n+2+1)/2 = (n+1)/2 + 1 by omega, sum_range_succ']
    have h (i : ℕ) : 2 * (n+2) - 1 - 4 * (i+1) = 2*n - 1 - 4*i := by omega
    simp_rw [h]
    rw [mul_add, chain_tail n, show 2 * (n+2) - 1 - 4 * 0 = 2*n+3 by omega]
    ring

/-- Pointwise evaluation of the exponent from the local determinant bound. -/
theorem twice_baseline (r q M : ℕ) (h : 2*M/q ≤ r) :
    2 * (baseline r q M : ℤ) = 2*r*(M/q : ℕ) +
      ((r : ℤ) - (2*M/q : ℕ)) * ((r : ℤ) - (2*M/q : ℕ) + 1) := by
  let n := r - 2*M/q
  have hn : (n : ℤ) = (r : ℤ) - (2*M/q : ℕ) := Int.ofNat_sub h
  have he (i : ℕ) : 2*r - 1 - 2*(2*M/q + 2*i) = 2*n - 1 - 4*i := by
    dsimp [n]
    omega
  have hl : (r+1-2*M/q)/2 = (n+1)/2 := by dsimp [n]; omega
  unfold baseline
  simp_rw [hl, he]
  have ht := congrArg Int.ofNat (chain_tail n)
  simp only [Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at ht
  rw [Nat.cast_add, Nat.cast_mul, mul_add, ht, hn]
  ring

/-- Sum of local exponents for step one. -/
theorem total_ordinary (r m : ℕ) (hm : 2*m ≤ r+1) :
    6 * (∑ M ∈ range m, (baseline r 1 M : ℤ)) =
    (m : ℤ) * (3*r*(r+1) - (3*r+3)*(m-1) + 2*(m-1)*(2*m-1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih (by omega)]
    have h := twice_baseline r 1 m (by omega)
    simp only [Nat.div_one, Nat.cast_mul, Nat.cast_ofNat] at h
    push_cast
    linear_combination 3 * h

/-- Sum of local exponents for step two. Pairing consecutive rows combines
one symmetric and one antisymmetric contribution. -/
theorem total_alternating (r m : ℕ) (hm : 2*m ≤ r) :
    6 * (∑ M ∈ range (2*m), (baseline r 2 M : ℤ)) =
    (2 : ℤ) * m * (3*(r : ℤ)^2 - 3*r*(m-1) + 2*(m-1)*(2*m-1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ, sum_range_succ,
      mul_add, mul_add, ih (by omega)]
    have h := twice_baseline r 2 (2*m) (by omega)
    have k := twice_baseline r 2 (2*m+1) (by omega)
    rw [show 2*m/2 = m by omega, show 2*(2*m)/2 = 2*m by omega] at h
    rw [show (2*m+1)/2 = m by omega, show 2*(2*m+1)/2 = 2*m+1 by omega] at k
    push_cast at h k ⊢
    linear_combination 3*h + 3*k

/-! # The four formulas of Theorem A.3

The determinant calculation gives a column sum minus a row sum. Write
`m` for the width, `q` for the step (1 or 2), and `N` for the number
of even monomials. A certificate column with pivot in row `i` has
degree bound `2*i + (r+2-q)%2`. Subtracting the row weights leaves
one constant term per pivot row, plus the first `m` column bounds
minus the first `m` row weights.
-/


/-- Raw cofactor degree before cancellation. -/
def rawDegree (r q m : ℕ) : ℤ :=
  let N := r * (q*m) / 2 + 1
  (m : ℤ) * r * (q*m) +
    (∑ i ∈ Ico m N, (2*(i : ℤ) + ((r + 2 - q)%2 : ℕ))) -
    ∑ i ∈ range N, 2*(i : ℤ)

theorem rawDegree_eq (r q m : ℕ) (hm : m ≤ r * (q*m) / 2 + 1) :
    rawDegree r q m = (m : ℤ) * r * (q*m) - m*((m : ℤ)-1) +
      ((↑(r*(q*m)/2 : ℕ) : ℤ) + 1 - m)*((r + 2 - q)%2 : ℕ) := by
  have hs (n : ℕ) : (∑ i ∈ range n, 2*(i : ℤ)) = (n : ℤ)*(n-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      push_cast
      ring
  unfold rawDegree
  dsimp only
  rw [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, Int.ofNat_sub hm,
    ← sum_range_add_sum_Ico (fun i => 2*(i : ℤ)) hm, hs]
  push_cast
  ring

/-- The raw estimate less the predicted common degree. -/
def degreeAfterCancellation (r q m : ℕ) : ℤ :=
  rawDegree r q m - (∑ M ∈ range (q*m), (baseline r q M : ℤ)) +
    ChainDimensions.lengths r (4/q) (q*m)

private theorem half_square (m : ℕ) :
    2 * (↑(m^2/2 : ℕ) : ℤ) = (m : ℤ)^2 - (m%2 : ℕ) := by
  have h : m^2%2 = m%2 := by
    rw [pow_two, Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one m with e|e <;> rw [e]
  have h' : 2 * (m^2/2) + m%2 = m^2 := by omega
  exact eq_sub_of_add_eq (by exact_mod_cast h')

private theorem enough_rows (r q m : ℕ) (hr : 2 ≤ r) (hq : 1 ≤ q) :
    m ≤ r * (q*m) / 2 + 1 := by
  have := Nat.mul_le_mul hr (show m ≤ q*m by simpa using Nat.mul_le_mul_right m hq)
  omega

/-- Ordinary even powers. -/
theorem degree_ordinary_even (m : ℕ) :
    3 * degreeAfterCancellation (2*m) 1 m = (m : ℤ)^3 - m + 3 := by
  have hrow : m ≤ 2*m*(1*m)/2 + 1 := by
    by_cases hm : m = 0
    · simp [hm]
    exact enough_rows _ _ _ (by omega) (by decide)
  have hs := total_ordinary (2*m) m (by omega)
  have hμ : (2*m+1)^2/8 = (m*(m+1))/2 := by
    rw [show (2*m+1)^2 = 4*(m*(m+1)) + 1 by ring]
    omega
  have hpar : 2 * (m * (m+1) / 2) = m*(m+1) := by
    have h : (m*(m+1))%2 = 0 := by
      rw [Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one m with e|e <;> rw [e] <;> omega
    omega
  have ht : 2 * (↑(m * (m+1) / 2 : ℕ) : ℤ) = (m : ℤ)*(m+1) := by exact_mod_cast hpar
  rw [degreeAfterCancellation, rawDegree_eq _ _ _ hrow, one_mul,
    show (2*m+2-1)%2 = 1 by omega, show 2*m*m/2 = m*m by rw [mul_assoc]; omega,
    show 4/1 = 4 by decide, ChainDimensions.ordinary _ _ (by omega), hμ]
  push_cast at hs ht ⊢
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  linear_combination -hs + 3*ht

/-- Ordinary odd powers with width `m`. The correction is `-1/2` for
odd `m` and zero for even `m`. -/
theorem degree_ordinary_odd (m : ℕ) (hm : 0 < m) :
    6 * degreeAfterCancellation (2*m-1) 1 m =
      2*(m : ℤ)^3 - 3*(m : ℤ)^2 + 4*m - 3*(m%2 : ℕ) := by
  have hrow : m ≤ (2*m-1)*(1*m)/2 + 1 := by
    by_cases h : m = 1
    · subst m; decide
    exact enough_rows _ _ _ (by omega) (by decide)
  have hs := total_ordinary (2*m-1) m (by omega)
  have hμ : (2*m-1+1)^2/8 = m^2/2 := by
    rw [show 2*m-1+1 = 2*m by omega, show (2*m)^2 = 4*m^2 by ring]
    omega
  rw [degreeAfterCancellation, rawDegree_eq _ _ _ hrow, one_mul,
    show (2*m-1+2-1)%2 = 0 by omega, show 4/1 = 4 by decide,
    ChainDimensions.ordinary _ _ (by omega), hμ]
  rw [Int.ofNat_sub (show 1 ≤ 2*m by omega)] at hs ⊢
  have ht := half_square m
  push_cast at hs ht ⊢
  linear_combination -hs + 3 * ht

private theorem alt_rows (r m : ℕ) (hm : 2*m ≤ r) : m ≤ r*(2*m)/2 + 1 := by
  by_cases h : m = 0
  · simp [h]
  exact enough_rows _ _ _ (by omega) (by decide)

/-- Alternating even powers. -/
theorem degree_alternating_even (m : ℕ) :
    3 * degreeAfterCancellation (2*m) 2 m = (m : ℤ)*(2*(m : ℤ)^2 + 1) := by
  have hs := total_alternating (2*m) m le_rfl
  have hμ : (2*m)^2/4 = m^2 := by rw [show (2*m)^2 = 4*m^2 by ring]; omega
  rw [degreeAfterCancellation, rawDegree_eq _ _ _ (alt_rows _ _ le_rfl),
    show (2*m+2-2)%2 = 0 by omega, show 4/2 = 2 by decide,
    ChainDimensions.alternating _ _ (by omega), hμ]
  push_cast at hs ⊢
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  linear_combination -hs

/-- Alternating odd powers. -/
theorem degree_alternating_odd (m : ℕ) :
    3 * degreeAfterCancellation (2*m+1) 2 m =
      2*(m : ℤ)^3 + 3*(m : ℤ)^2 - 2*m + 3 := by
  have hs := total_alternating (2*m+1) m (by omega)
  have hμ : (2*m+1)^2/4 = m*(m+1) := by
    rw [show (2*m+1)^2 = 4*(m*(m+1)) + 1 by ring]
    omega
  have hd : (2*m+1)*(2*m)/2 = (2*m+1)*m := by
    rw [show (2*m+1)*(2*m) = 2*((2*m+1)*m) by ring]
    omega
  rw [degreeAfterCancellation, rawDegree_eq _ _ _ (alt_rows _ _ (by omega)), hd,
    show (2*m+1+2-2)%2 = 1 by omega, show 4/2 = 2 by decide,
    ChainDimensions.alternating _ _ (by omega), hμ]
  push_cast at hs ⊢
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  linear_combination -hs

end BinomialPowerSums.Cofactor

/-! # Degree and cancellation of polynomial minors

We first bound a determinant using column and row weights. The local
divisibilities for a fixed cofactor then give a *single* polynomial
quotient with all the residual orders, and the degree calculation of
Appendix A applies to this quotient. We use the index `M = L-j`.
-/

namespace BinomialPowerSums.Cofactor
open Finset Polynomial

noncomputable section

/-- Negative degree bounds force zero entries. Summing the bounds along
a permutation subtracts each row weight once. -/
theorem det_degree_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ[X]) (w v : ι → ℤ)
    (h : ∀ i j, A i j ≠ 0 → ((A i j).natDegree : ℤ) ≤ w j - v i)
    (hn : A.det ≠ 0) :
    (A.det.natDegree : ℤ) ≤ (∑ j, w j) - ∑ i, v i := by
  let b := (∑ j, w j) - ∑ i, v i
  have hp (σ : Equiv.Perm ι) (hs : (∏ j, A (σ j) j) ≠ 0) :
      ((∏ j, A (σ j) j).natDegree : ℤ) ≤ b := by
    have he := sum_le_sum (s := univ) (fun j hj ↦
      h (σ j) j (fun e => hs (prod_eq_zero hj e)))
    rw [sum_sub_distrib, Equiv.sum_comp σ v] at he
    have hd := natDegree_prod_le univ (fun j ↦ A (σ j) j)
    have hd' := Int.ofNat_le.mpr hd
    rw [Nat.cast_sum] at hd'
    exact hd'.trans he
  have hb : 0 ≤ b := by
    by_contra! hb
    apply hn
    rw [Matrix.det_apply]
    apply sum_eq_zero
    intro σ _
    have hz : (∏ j, A (σ j) j) = 0 := by
      by_contra hs
      have := hp σ hs
      omega
    rw [hz, smul_zero]
  change _ ≤ b
  suffices A.det.natDegree ≤ b.toNat by omega
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have he : (∏ j, A (σ j) j).natDegree ≤ b.toNat := by
    by_cases hz : (∏ j, A (σ j) j) = 0
    · simp [hz]
    have := hp σ hz
    omega
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ|hσ
  · rwa [hσ, one_smul]
  · rwa [hσ, Units.neg_smul, one_smul, natDegree_neg]

/-- The factor at the row `n = -(L-M)`. -/
def rowFactor (L M : ℕ) : ℚ[X] := X - C (-(↑(L-M : ℕ) : ℚ))

def factorProduct (L : ℕ) (e : ℕ → ℕ) : ℚ[X] :=
  ∏ M ∈ range L, rowFactor L M ^ e M

theorem factorProduct_monic (L : ℕ) (e : ℕ → ℕ) :
    (factorProduct L e).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => (monic_X_sub_C _).pow _)

theorem factorProduct_degree (L : ℕ) (e : ℕ → ℕ) :
    (factorProduct L e).natDegree = ∑ M ∈ range L, e M := by
  unfold factorProduct rowFactor
  rw [natDegree_prod_of_monic (range L) (fun i => (X - C (-(↑(L-i : ℕ) : ℚ))) ^ e i)
    (fun i _ => (monic_X_sub_C _).pow _)]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one]

theorem factorProduct_dvd (L : ℕ) (e : ℕ → ℕ) (P : ℚ[X])
    (h : ∀ M < L, rowFactor L M ^ e M ∣ P) : factorProduct L e ∣ P := by
  apply prod_dvd_of_coprime
  · intro i hi j hj hij
    have hi' : i < L := mem_range.mp hi
    have hj' : j < L := mem_range.mp hj
    have hne : (-(↑(L-i : ℕ) : ℚ)) ≠ -(↑(L-j : ℕ) : ℚ) := by
      simp only [ne_eq, neg_inj, Nat.cast_inj]
      omega
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).pow
  · exact fun i hi => h i (mem_range.mp hi)

/-- Combine the local divisibilities, cancelling only the prescribed common
part. The residual product divides the quotient, even when the minor is zero. -/
theorem cancel_row_factors (L : ℕ) (e f : ℕ → ℕ) (P : ℚ[X])
    (h : ∀ M < L, rowFactor L M ^ (e M + f M) ∣ P) :
    ∃ Q : ℚ[X], P = factorProduct L e * Q ∧ factorProduct L f ∣ Q ∧
      (P ≠ 0 → P.natDegree = (∑ M ∈ range L, e M) + Q.natDegree) := by
  have hd := factorProduct_dvd L (fun M => e M + f M) P h
  have he : factorProduct L (fun M => e M + f M) = factorProduct L e * factorProduct L f := by
    simp only [factorProduct, pow_add, prod_mul_distrib]
  rw [he] at hd
  obtain ⟨R, hR⟩ := hd
  rw [mul_assoc] at hR
  refine ⟨_, hR, dvd_mul_right _ _, ?_⟩
  intro hn
  have hq : factorProduct L f * R ≠ 0 :=
    fun hz => hn (hR.trans (by rw [hz, mul_zero]))
  rw [hR, natDegree_mul (factorProduct_monic L e).ne_zero hq, factorProduct_degree]


/-- Contribution of the `j`-th retained column, after omitting a shift
column. The pivots are in rows `m, …, N-1`. -/
def columnWeight (r q m j : ℕ) : ℤ :=
  if j < m then (r : ℤ) * (q*m) else 2*(j : ℤ) + ((r+2-q)%2 : ℕ)

theorem weight_sum {r q m N : ℕ} (hN : N = r*(q*m)/2 + 1) (hm : m ≤ N) :
    (∑ j : Fin N, columnWeight r q m j.val) - (∑ i : Fin N, 2*(i.val : ℤ)) =
      rawDegree r q m := by
  subst N
  rw [Fin.sum_univ_eq_sum_range (columnWeight r q m),
    Fin.sum_univ_eq_sum_range (fun i => 2*(i : ℤ)),
    ← sum_range_add_sum_Ico (columnWeight r q m) hm]
  have hs : ∑ j ∈ range m, columnWeight r q m j = (m : ℤ) * r * (q*m) := by
    trans ∑ _j ∈ range m, (r : ℤ) * (q*m)
    · exact sum_congr rfl fun j hj => if_pos (mem_range.mp hj)
    rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]
  rw [hs]
  unfold rawDegree
  dsimp only
  congr 2
  apply sum_congr rfl
  intro j hj
  exact if_neg (not_lt.mpr (mem_Ico.mp hj).1)

/-- Passing from the separate local bounds to the predicted degree. The
residual factors stay in the cofactor after common cancellation. -/
theorem reduced_minor {r q m N : ℕ} (A : Matrix (Fin N) (Fin N) ℚ[X])
    (hN : N = r*(q*m)/2 + 1) (hm : m ≤ N)
    (hw : ∀ i j, A i j ≠ 0 → ((A i j).natDegree : ℤ) ≤
      columnWeight r q m j.val - 2*(i.val : ℤ))
    (e f : ℕ → ℕ)
    (he : ∀ M < q*m, e M + (r - 1 - 4/q*M) = baseline r q M)
    (hd : ∀ M < q*m, rowFactor (q*m) M ^ (e M + f M) ∣ A.det) :
    ∃ Q : ℚ[X], A.det = factorProduct (q*m) e * Q ∧ factorProduct (q*m) f ∣ Q ∧
      (A.det ≠ 0 → (Q.natDegree : ℤ) ≤ degreeAfterCancellation r q m) := by
  obtain ⟨Q, hQ, hf, hdQ⟩ := cancel_row_factors _ _ _ _ hd
  refine ⟨Q, hQ, hf, fun hn => ?_⟩
  have hb := det_degree_le A (fun j => columnWeight r q m j.val) (fun i => 2*(i.val : ℤ)) hw hn
  rw [weight_sum hN hm, hdQ hn, Nat.cast_add] at hb
  have he' : ∑ M ∈ range (q*m), (baseline r q M : ℤ) =
      (↑(∑ M ∈ range (q*m), e M) : ℤ) + ChainDimensions.lengths r (4/q) (q*m) := by
    unfold ChainDimensions.lengths
    rw [Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← he i (mem_range.mp hi), Nat.cast_add]
  rw [degreeAfterCancellation, he']
  omega

end
end BinomialPowerSums.Cofactor
