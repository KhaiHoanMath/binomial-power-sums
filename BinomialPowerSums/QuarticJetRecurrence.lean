import BinomialPowerSums.DeformedSummation
import BinomialPowerSums.HarmonicCoefficient

/-! # A quartic certificate on the two deformed rows -/

namespace BinomialPowerSums.QuarticJet

open Polynomial Finset Companions DeformationBridge Telescoping

noncomputable section

private def symbol (a : ℚ) (j : ℕ) : ℚ[X] := (X+C (a/2))^4 * (X-C (1/2:ℚ))^j

set_option maxHeartbeats 2000000 in
private theorem certificate (a : ℚ) :
    (a^3*(a*(a-1))^4) • (1:ℚ[X]) -
      (2*(2*a-1)*(3*a^2-3*a+1)*(a-1)^4) • falling (a/2) 4 1 -
      (4*(a-1)*(4*a-5)*(4*a-3)) • falling (a/2) 4 2 =
    (-8*(a-1)*(4*a-3)) • symbol a 5 +
    (-4*(a-1)^2*(54*a^2-113*a+55)) • symbol a 3 +
    (-(a-1)^4*(184*a^2-311*a+135)/2) • symbol a 1 +
    (8*(a-1)*(4*a-3)) • X^9 +
    (8*(a-1)*(65*a^3-204*a^2+203*a-65)) • X^7 +
    ((a-1)*(866*a^5-4363*a^4+8394*a^3-7598*a^2+3184*a-480)) • X^5 +
    (a*(a-1)*(575*a^6-3670*a^5+9645*a^4-13159*a^3+9664*a^2-3552*a+496)/2) • X^3 +
    (a^3*(a-1)*(504*a^6-3615*a^5+11212*a^4-19012*a^3+18336*a^2-9408*a+1984)/32) • X := by
  apply Polynomial.funext
  intro x
  simp [falling, symbol, Finset.prod_range_succ, Polynomial.smul_eq_C_mul]
  ring

set_option maxHeartbeats 1000000 in
/-- The quartic recurrence holds on both rows from the first admissible index. -/
theorem recurrence (i : ℕ) (hi : i < 2) (n : ℕ) :
    ((n:ℚ)+2)^3 * ordinaryCompanion 4 i (n+2) =
      2*(2*((n:ℚ)+2)-1)*(3*((n:ℚ)+2)^2-3*((n:ℚ)+2)+1)*ordinaryCompanion 4 i (n+1) +
      4*((n:ℚ)+1)*(4*((n:ℚ)+2)-5)*(4*((n:ℚ)+2)-3)*ordinaryCompanion 4 i n := by
  let N := n+2
  let L := DeformedRows.row 1 4 (2*i) N
  have hd : Even (2*i) := even_two_mul i
  have hr : 2*i < 4 := by omega
  have hfall (j : ℕ) (hj : j ≤ N) : L (falling ((N:ℚ)/2) 4 j) =
      (N.descFactorial j : ℚ)^4 * ordinaryCompanion 4 i (N-j) := by
    have h := lower_falling 1 4 (2*i) N j (by norm_num) hd hr (by simp) hj
    rw [restore 1 4 (2*i) N (by norm_num) hd (by simp)] at h
    simpa only [L, DeformedRows.row_one, ordinaryCompanion, ordinarySeries] using h
  have hsym (j : ℕ) (hj : Odd j) : L (symbol N j) = 0 := by
    have h := lower_symbol 1 4 (2*i) N j (by norm_num) hd hr (by simp)
      (by simp [hj.neg_one_pow]) (show 0 < N by dsimp [N]; omega)
    rw [restore 1 4 (2*i) N (by norm_num) hd (by simp)] at h
    exact h
  have hodd (j : ℕ) (hj : Odd j) : L (X^j) = 0 :=
    DeformedRows.odd_monomial_zero 1 4 (2*i) N j (by norm_num) (by simp [hj.neg_one_pow]) hd
  have h₁ : L 1 = ordinaryCompanion 4 i N := by
    simp only [L, DeformedRows.row_one, ordinaryCompanion, ordinarySeries]
  have h := congrArg L (certificate N)
  simp only [map_sub, map_add, map_smul, smul_eq_mul, h₁, hfall 1 (by dsimp [N]; omega),
    hfall 2 (by dsimp [N]; omega), hsym 1 (by decide), hsym 3 (by decide), hsym 5 (by decide), hodd 9 (by decide), hodd 7 (by decide),
    hodd 5 (by decide), hodd 3 (by decide), show L X = 0 by simpa using hodd 1 (by decide),
    mul_zero, add_zero] at h
  dsimp [N] at h
  simp only [Nat.add_sub_cancel, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one] at h
  apply mul_left_cancel₀ (by positivity : (((n:ℚ)+2)*((n:ℚ)+1))^4 ≠ 0)
  linear_combination h

end
end BinomialPowerSums.QuarticJet
