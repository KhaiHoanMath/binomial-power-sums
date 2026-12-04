import BinomialPowerSums.Pascal
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Finite summation of centered telescoping certificates

`row` tests a function of `t = k-N/2` against a signed binomial row. The
reflection argument is valid when `ε² = 1`; the coefficient projection onto
even powers preserves the row on precisely the rows used in the construction.
-/

namespace BinomialPowerSums.RowSummation

noncomputable section

open Finset Polynomial

/-- Weighted sum with the coordinate centered at `N/2`. -/
def row (ε : ℚ) (r N : ℕ) (f : ℚ → ℚ) : ℚ :=
  ∑ k ∈ range (N+1), ε^k * (N.choose k : ℚ)^r * f ((k : ℚ)-N/2)

/-- A row as a linear functional on the compressed polynomial variable `t²`. -/
def compressed (ε : ℚ) (r N : ℕ) : ℚ[X] →ₗ[ℚ] ℚ where
  toFun P := row ε r N (fun t => P.eval (t^2))
  map_add' P Q := by simp [row, mul_add, sum_add_distrib]
  map_smul' c P := by
    simp only [row, eval_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    ring

private theorem sign_reflect (ε : ℚ) (hε : ε^2 = 1) {k N : ℕ} (hk : k ≤ N) :
    ε^(N-k) = ε^N * ε^k := by
  have hz : ε^k * ε^k = 1 := by rw [← mul_pow, ← sq, hε, one_pow]
  calc
    _ = ε^(N-k) * (ε^k * ε^k) := by rw [hz, mul_one]
    _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]

/-- Reflect the entire finite interval, including both endpoints. -/
theorem row_reflect (ε : ℚ) (hε : ε^2 = 1) (r N : ℕ) (f : ℚ → ℚ) :
    row ε r N (fun t => f (-t)) = ε^N * row ε r N f := by
  unfold row
  rw [← sum_range_reflect (fun k : ℕ => ε^k * (N.choose k : ℚ)^r * f (-((k : ℚ)-N/2))) (N+1),
    Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range_succ_iff.mp hk
  simp only [Nat.add_sub_cancel, Nat.choose_symm hk', Nat.cast_sub hk', sign_reflect ε hε hk']
  rw [show -((N : ℚ)-k-N/2) = (k : ℚ)-N/2 by ring]
  ring

private theorem contracted_eval (P : ℚ[X]) (t : ℚ) :
    2*(contract 2 P).eval (t^2) = P.eval t + P.eval (-t) := by
  have E : C 2 * expand ℚ 2 (contract 2 P) = P + P.comp (C (-1) * X) := by
    ext n
    rw [coeff_C_mul, coeff_add, comp_C_mul_X_coeff, coeff_expand (by decide : 0 < 2)]
    by_cases h : 2 ∣ n
    · obtain ⟨k,rfl⟩ := h
      simp [coeff_contract, pow_mul, Nat.mul_comm k 2]
      ring
    · rw [if_neg h]
      have ho : Odd n := Nat.odd_iff.mpr (by omega)
      rw [ho.neg_one_pow]
      ring
  have := congrArg (fun F : ℚ[X] => F.eval t) E
  simpa [Polynomial.expand_eval] using this

/-- Compressing the even coefficients leaves the signed sum unchanged whenever
reflection preserves its coefficients. -/
theorem compressed_contract (ε : ℚ) (hε : ε^2=1) (r N : ℕ) (hN : ε^N=1) (P : ℚ[X]) :
    compressed ε r N (contract 2 P) = row ε r N P.eval := by
  have he : 2 * compressed ε r N (contract 2 P) =
      row ε r N P.eval + row ε r N (fun t => P.eval (-t)) := by
    change 2 * (∑ k ∈ range (N+1), _) = _
    unfold row
    rw [Finset.mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    dsimp only
    linear_combination ε^k * (N.choose k : ℚ)^r * contracted_eval P ((k : ℚ)-N/2)
  rw [row_reflect ε hε r N P.eval, hN, one_mul] at he
  linarith

/-- Multiplication by `k^r` lowers the row index by one after a single column shift. -/
theorem lower_row (ε : ℚ) {r : ℕ} (hr : 0 < r) (N : ℕ) (f : ℚ → ℚ) :
    row ε r (N+1) (fun t => (t+((N+1 : ℕ) : ℚ)/2)^r * f (t-1/2)) =
    ε * ((N : ℚ)+1)^r * row ε r N f := by
  unfold row
  rw [sum_range_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, zero_sub, neg_add_cancel, zero_pow hr.ne', zero_mul, mul_zero, add_zero]
  apply sum_congr rfl
  intro k _
  push_cast
  have he : (N+1).choose (k+1) * (k+1) = (N+1) * N.choose k := (Nat.add_one_mul_choose_eq N k).symm
  have he' : ((N+1).choose (k+1) : ℚ) * ((k : ℚ)+1) = ((N : ℚ)+1) * (N.choose k : ℚ) := by
    exact_mod_cast he
  rw [pow_succ ε k, show (k : ℚ)+1-((N : ℚ)+1)/2+((N : ℚ)+1)/2 = (k : ℚ)+1 by ring,
    show (k : ℚ)+1-((N : ℚ)+1)/2-1/2 = (k : ℚ)-N/2 by ring]
  calc
    _ = (ε^k * ε) * (((N+1).choose (k+1) : ℚ) * ((k : ℚ)+1))^r * f ((k : ℚ)-N/2) := by rw [mul_pow]; ring
    _ = _ := by rw [he', mul_pow]; ring

/-- Vanishing of the centered certificate symbol at a positive row. -/
theorem row_symbol (ε : ℚ) (hε : ε^2=1) {r : ℕ} (hr : 0 < r) (N j : ℕ)
    (hodd : ε^N * (-1 : ℚ)^j = -1) :
    row ε r (N+1) (fun t => (t+((N+1 : ℕ) : ℚ)/2)^r * (t-1/2)^j) = 0 := by
  rw [lower_row ε hr N (fun t => t^j)]
  have href := row_reflect ε hε r N (fun t => t^j)
  have hneg : row ε r N (fun t => (-t)^j) = (-1 : ℚ)^j * row ε r N (fun t => t^j) := by
    simp only [row, Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  rw [hneg] at href
  have hp : (ε^N)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hε, one_pow]
  have hzero : row ε r N (fun t => t^j) = 0 := by
    linear_combination -(ε^N/2)*href + (row ε r N (fun t => t^j)/2)*hodd -
      (row ε r N (fun t => t^j)/2)*hp
  rw [hzero, mul_zero]

/-- Each parity-compatible telescope is killed by the compressed row functional. -/
theorem compressed_symbol (ε : ℚ) (hε : ε^2=1) {r : ℕ} (hr : 0 < r) (N j : ℕ)
    (hN : ε^N=1) (hpar : ε^(N-1)*(-1 : ℚ)^j = -1) (hpos : 0 < N) :
    compressed ε r N (contract 2 ((X + C ((N : ℚ)/2))^r * (X - C (1/2 : ℚ))^j)) = 0 := by
  rw [compressed_contract ε hε r N hN]
  obtain ⟨M,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  simpa only [eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_sub] using
    row_symbol ε hε hr M j (by simpa using hpar)

private theorem choose_mul_falling {N k j : ℕ} (hk : k ≤ N) (hj : j ≤ N) :
    N.choose k * (N-k).descFactorial j = N.descFactorial j * (N-j).choose k := by
  by_cases h : j ≤ N-k
  · have he := Nat.choose_mul (n := N) (k := N-k) (s := j) h
    rw [Nat.choose_symm hk, show N-k-j = (N-j)-k by omega, Nat.choose_symm (by omega)] at he
    simp only [Nat.descFactorial_eq_factorial_mul_choose]
    linear_combination j.factorial * he
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : N-k<j),
      Nat.choose_eq_zero_of_lt (by omega : N-j<k)]

/-- The unsymmetrized falling-factorial row multiplier realizing shift `j`. -/
def shifted (N j r : ℕ) : ℚ[X] := (∏ l ∈ range j, (C ((N : ℚ)/2-l) - X))^r

private theorem shifted_eval {N k : ℕ} (hk : k ≤ N) (j r : ℕ) :
    (shifted N j r).eval ((k : ℚ)-N/2) = ((N-k).descFactorial j : ℚ)^r := by
  simp only [shifted, eval_pow, eval_prod, eval_sub, eval_C, eval_X]
  rw [← descPochhammer_eval_eq_descFactorial ℚ, descPochhammer_eval_eq_prod_range]
  congr 1
  apply Finset.prod_congr rfl
  intro l _
  rw [Nat.cast_sub hk]
  ring

/-- Binomial row before the manuscript's optional outer sign normalization. -/
def raw (ε : ℚ) (r N : ℕ) : ℚ := ∑ k ∈ range (N+1), ε^k * (N.choose k : ℚ)^r

/-- Ordinary rows use sign `+1`. -/
theorem raw_one (r N : ℕ) : raw 1 r N = (ordinary r N : ℚ) := by simp [raw, ordinary]

/-- The outer sign recovers the normalized alternating sum at an even row. -/
theorem raw_neg_one (r n : ℕ) : (-1 : ℚ)^n * raw (-1) r (2*n) = (alternating r n : ℚ) := by
  simp [raw, alternating]

/-- Compressing the shifted row multiplies the lower ordinary or signed sum by
the indicated positive falling factorial. -/
theorem compressed_falling (ε : ℚ) (hε : ε^2=1) {r : ℕ} (hr : 0 < r) {N j : ℕ}
    (hN : ε^N=1) (hj : j ≤ N) :
    compressed ε r N (contract 2 (shifted N j r)) = (N.descFactorial j : ℚ)^r * raw ε r (N-j) := by
  rw [compressed_contract ε hε r N hN]
  unfold row raw
  rw [Finset.mul_sum]
  let f (k : ℕ) := (N.descFactorial j : ℚ)^r * (ε^k * ((N-j).choose k : ℚ)^r)
  trans ∑ k ∈ range (N+1), f k
  · apply sum_congr rfl
    intro k hk
    have hk' := mem_range_succ_iff.mp hk
    have he : (N.choose k : ℚ) * ((N-k).descFactorial j : ℚ) =
        (N.descFactorial j : ℚ) * ((N-j).choose k : ℚ) := by exact_mod_cast choose_mul_falling hk' hj
    dsimp only
    rw [shifted_eval hk' j r]
    dsimp [f]
    calc
      _ = ε^k * ((N.choose k : ℚ) * ((N-k).descFactorial j : ℚ))^r := by rw [mul_pow]; ring
      _ = _ := by rw [he, mul_pow]; ring
  · symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ h
    have hlt : N-j < k := by simpa using h
    simp [Nat.choose_eq_zero_of_lt hlt, hr.ne']

end
end BinomialPowerSums.RowSummation
