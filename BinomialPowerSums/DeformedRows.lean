import BinomialPowerSums.Companions
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Finite telescoping on the formal binomial deformations

Moving one step down a binomial row cancels one geometric factor. The omitted
endpoint has a factor `X^r`, so every coefficient of degree below `r` satisfies
the resulting lowering identities.
-/

namespace BinomialPowerSums.DeformedRows

open Finset PowerSeries
open Companions (side geometric reciprocalWeight)

noncomputable section

abbrev Series := PowerSeries ℚ

def amplitude (N k : ℕ) : Series :=
  (N.choose k : Series) * side reciprocalWeight k * side (fun i => -reciprocalWeight i) (N-k)

def node (N k : ℕ) : Series := C ((k:ℚ)-N/2) - X

def full (e : ℤ) (r N : ℕ) (f : Series → Series) : Series :=
  ∑ k ∈ range (N+1), (e:Series)^k * amplitude N k ^ r * f (node N k)

def weighted (e : ℤ) (r d N : ℕ) (f : Series → Series) : ℚ :=
  coeff d (full e r N f)

def row (e : ℤ) (r d N : ℕ) : Polynomial ℚ →ₗ[ℚ] ℚ where
  toFun P := weighted e r d N (fun x => P.eval₂ C x)
  map_add' P Q := by simp [weighted, full, Polynomial.eval₂_add, mul_add, sum_add_distrib]
  map_smul' c P := by
    change coeff d (∑ k ∈ range (N+1), _ * (c • P).eval₂ C (node N k)) = c * _
    simp only [Polynomial.smul_eq_C_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    unfold weighted full
    rw [← PowerSeries.coeff_C_mul]
    rw [Finset.mul_sum]
    apply congrArg (PowerSeries.coeff d)
    apply Finset.sum_congr rfl
    intro k _
    ring

@[simp] theorem row_one (e : ℤ) (r d N : ℕ) :
    row e r d N 1 = coeff d (Companions.row e r N reciprocalWeight) := by
  simp [row, weighted, full, amplitude, Companions.row, mul_pow, mul_assoc]

private theorem cancel_factor (a q : ℚ) :
    geometric a * (C q - C (a*q)*X) = C q := by
  calc
    _ = (geometric a*(1-C a*X))*C q := by rw [map_mul]; ring
    _ = _ := by rw [Companions.geometric_mul_one_sub, one_mul]

private theorem peel (k : ℕ) :
    side reciprocalWeight (k+1) * (C (k+1:ℚ)-X) = side reciprocalWeight k * C (k+1:ℚ) := by
  have h := cancel_factor ((k+1:ℚ)⁻¹) (k+1)
  have hn : (k+1:ℚ) ≠ 0 := by positivity
  simpa [side, reciprocalWeight, prod_range_succ, hn, mul_assoc] using
    congrArg (fun z => side reciprocalWeight k*z) h

private theorem peel_neg (k : ℕ) :
    side (fun i => -reciprocalWeight i) (k+1) * (C (k+1:ℚ)+X) =
    side (fun i => -reciprocalWeight i) k * C (k+1:ℚ) := by
  have h := cancel_factor (-((k+1:ℚ)⁻¹)) (k+1)
  have hn : (k+1:ℚ) ≠ 0 := by positivity
  simpa [side, reciprocalWeight, prod_range_succ, hn, mul_assoc] using
    congrArg (fun z => side (fun i => -reciprocalWeight i) k*z) h

private theorem amplitude_left (N k : ℕ) :
    amplitude (N+1) (k+1) * (C (k+1:ℚ)-X) = C (N+1:ℚ) * amplitude N k := by
  have h := congrArg (fun n : ℕ => (n:Series)) (Nat.add_one_mul_choose_eq N k)
  push_cast at h
  simp only [amplitude, Nat.add_sub_add_right, map_add, map_natCast, map_one]
  calc
    _ = ((N+1).choose (k+1) : Series) * (side reciprocalWeight (k+1) *
      (C (k+1:ℚ)-X)) * side (fun i => -reciprocalWeight i) (N-k) := by simp; ring
    _ = _ := by
      rw [peel]
      simp
      linear_combination -(side reciprocalWeight k * side (fun i => -reciprocalWeight i) (N-k)) * h

private theorem amplitude_right (N k : ℕ) (hk : k ≤ N) :
    amplitude (N+1) k * (C ((N:ℚ)+1-k)+X) = C (N+1:ℚ) * amplitude N k := by
  have h := congrArg (fun n : ℕ => (n:Series)) (Nat.choose_mul_succ_eq N k)
  push_cast [Nat.cast_sub (by omega : k ≤ N+1)] at h
  have hpeel := peel_neg (N-k)
  rw [show N-k+1 = N+1-k by omega, Nat.cast_sub hk] at hpeel
  have he : (N:ℚ)-k+1 = (N:ℚ)+1-k := by ring
  rw [he] at hpeel
  unfold amplitude
  calc
    _ = ((N+1).choose k : Series) * side reciprocalWeight k *
      (side (fun i => -reciprocalWeight i) (N+1-k) * (C ((N:ℚ)+1-k)+X)) := by ring
    _ = _ := by
      rw [hpeel]
      simp
      linear_combination -(side reciprocalWeight k * side (fun i => -reciprocalWeight i) (N-k)) * h

private theorem endpoint_coeff (r d : ℕ) (hd : d < r) (a : Series) :
    coeff d (X^r * a) = 0 := by rw [coeff_X_pow_mul', if_neg (by omega)]

/-- Left lowering, with the omitted summand at the left endpoint. -/
theorem left_lower (e : ℤ) (r d N : ℕ) (hd : d < r) (f : Series → Series) :
    weighted e r d (N+1) (fun x => (x+C (((N:ℚ)+1)/2))^r * f (x-C (1/2:ℚ))) =
      (e:ℚ)*((N:ℚ)+1)^r * weighted e r d N f := by
  unfold weighted full
  rw [sum_range_succ', map_add, ← coeff_C_mul, Finset.mul_sum]
  have hn (k : ℕ) : node (N+1) k + C (((N:ℚ)+1)/2) = C (k:ℚ)-X := by
    unfold node
    simp only [Nat.cast_succ, add_div, one_div, map_sub, map_add]
    ring
  have hs (k : ℕ) : node (N+1) (k+1) - C (1/2:ℚ) = node N k := by
    have he := congrArg (C (R := ℚ)) (show ((k:ℚ)+1)-((N:ℚ)+1)/2-1/2 = k-N/2 by ring)
    simp only [node, Nat.cast_succ, map_sub] at he ⊢
    linear_combination he
  have he : coeff d ((e:Series)^0 * amplitude (N+1) 0 ^r *
      ((node (N+1) 0 + C (((N:ℚ)+1)/2))^r * f (node (N+1) 0-C (1/2:ℚ)))) = 0 := by
    rw [hn, Nat.cast_zero, map_zero, zero_sub, neg_eq_neg_one_mul, mul_pow]
    convert endpoint_coeff r d hd ((-1)^r * amplitude (N+1) 0 ^r * f (node (N+1) 0-C (1/2:ℚ))) using 2
    ring
  rw [he, add_zero]
  apply congrArg (coeff d)
  apply sum_congr rfl
  intro k _
  dsimp only
  rw [hn, hs, Nat.cast_succ, pow_succ]
  have h := congrArg (fun a : Series => a^r) (amplitude_left N k)
  simp only [mul_pow] at h
  simp only [map_mul, map_pow, map_intCast]
  linear_combination (e:Series)^k * (e:Series) * f (node N k) * h

/-- Right lowering, with the omitted summand at the right endpoint. -/
theorem right_lower (e : ℤ) (r d N : ℕ) (hd : d < r) (f : Series → Series) :
    weighted e r d (N+1) (fun x => (C (((N:ℚ)+1)/2)-x)^r * f (x+C (1/2:ℚ))) =
      ((N:ℚ)+1)^r * weighted e r d N f := by
  unfold weighted full
  rw [sum_range_succ, map_add, ← coeff_C_mul, Finset.mul_sum]
  have hn (k : ℕ) : C (((N:ℚ)+1)/2) - node (N+1) k = C ((N:ℚ)+1-k)+X := by
    have he := congrArg (C (R := ℚ)) (show ((N:ℚ)+1)/2-((k:ℚ)-((N:ℚ)+1)/2) = (N:ℚ)+1-k by ring)
    simp only [node, Nat.cast_succ, map_sub] at he ⊢
    linear_combination he
  have hs (k : ℕ) : node (N+1) k + C (1/2:ℚ) = node N k := by
    unfold node
    simp only [Nat.cast_succ, add_div, one_div, map_sub, map_add]
    ring
  have he : coeff d ((e:Series)^(N+1) * amplitude (N+1) (N+1)^r *
      ((C (((N:ℚ)+1)/2) - node (N+1) (N+1))^r * f (node (N+1) (N+1)+C (1/2:ℚ)))) = 0 := by
    rw [hn, Nat.cast_succ, sub_self, map_zero, zero_add]
    convert endpoint_coeff r d hd ((e:Series)^(N+1) * amplitude (N+1) (N+1)^r * f (node (N+1) (N+1)+C (1/2:ℚ))) using 2
    ring
  rw [he, add_zero]
  apply congrArg (coeff d)
  apply sum_congr rfl
  intro k hk
  dsimp only
  rw [hn, hs]
  have h := congrArg (fun a : Series => a^r) (amplitude_right N k (mem_range_succ_iff.mp hk))
  simp only [mul_pow] at h
  simp only [map_pow]
  linear_combination (e:Series)^k * f (node N k) * h

private theorem rescale_C' (q a : ℚ) : PowerSeries.rescale q (C a) = C a := by
  ext d
  cases d <;> simp [PowerSeries.coeff_rescale]

private theorem amplitude_reflect (N k : ℕ) (hk : k ≤ N) :
    PowerSeries.rescale (-1:ℚ) (amplitude N k) = amplitude N (N-k) := by
  simp only [amplitude, map_mul, map_natCast, Companions.side, map_prod, Companions.rescale_geometric,
    neg_one_mul, neg_neg, Nat.choose_symm hk, Nat.sub_sub_self hk]
  ring

private theorem node_reflect (N k : ℕ) (hk : k ≤ N) :
    PowerSeries.rescale (-1:ℚ) (node N k) = -node N (N-k) := by
  have h := congrArg (C (R := ℚ)) (show (k:ℚ)-N/2 = -(((N:ℚ)-k)-N/2) by ring)
  simp only [node, map_sub, rescale_C', rescale_X, map_neg, map_one, neg_one_mul,
    Nat.cast_sub hk] at h ⊢
  linear_combination h

private theorem full_monomial_reflect (e : ℤ) (he : e^2=1) (r N j : ℕ) :
    rescale (-1:ℚ) (full e r N (fun x => x^j)) =
      ((e:Series)^N * (-1:Series)^j) * full e r N (fun x => x^j) := by
  simp only [full, map_sum, map_mul, map_pow, map_intCast, Finset.mul_sum]
  apply Finset.sum_bij' (fun k _ => N-k) (fun k _ => N-k)
  · intro k hk; simp only [mem_range] at *; omega
  · intro k hk; simp only [mem_range] at *; omega
  · intro k hk; have := mem_range.mp hk; omega
  · intro k hk; have := mem_range.mp hk; omega
  · intro k hk
    have hk' := mem_range_succ_iff.mp hk
    have he' : (e:Series)^2 = 1 := by
      simpa only [Int.cast_pow, Int.cast_one] using congrArg (Int.cast : ℤ → Series) he
    have hsign : (e:Series)^k = (e:Series)^N*(e:Series)^(N-k) := by
      have hsq : (e:Series)^(N-k) * (e:Series)^(N-k) = 1 := by
        rw [← mul_pow, ← sq, he', one_pow]
      calc
        _ = (e:Series)^k*((e:Series)^(N-k)*(e:Series)^(N-k)) := by rw [hsq,mul_one]
        _ = _ := by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hk']
    rw [amplitude_reflect N k hk', node_reflect N k hk', hsign, neg_eq_neg_one_mul, mul_pow]
    ring

/-- Reflection kills an odd signed monomial in each even deformation degree. -/
theorem odd_monomial_zero (e : ℤ) (r d N j : ℕ) (he2 : e^2=1)
    (hpar : (e:ℚ)^N*(-1:ℚ)^j = -1) (hdEven : Even d) :
    row e r d N (Polynomial.X^j) = 0 := by
  have h := full_monomial_reflect e he2 r N j
  have hsign : (e:Series)^N * (-1:Series)^j = -1 := by
    simpa only [map_mul, map_pow, map_intCast, map_neg, map_one] using congrArg (C (R := ℚ)) hpar
  rw [hsign, neg_one_mul] at h
  have hh := congrArg (PowerSeries.coeff d) h
  rw [coeff_rescale, hdEven.neg_one_pow, one_mul, map_neg] at hh
  change coeff d (full e r N (fun z => (Polynomial.X ^ j).eval₂ C z)) = 0
  simpa only [Polynomial.eval₂_pow, Polynomial.eval₂_X] using
    (show coeff d (full e r N fun x => x^j) = 0 by linarith)


end

end BinomialPowerSums.DeformedRows
