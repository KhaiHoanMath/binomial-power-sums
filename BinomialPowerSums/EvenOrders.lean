import BinomialPowerSums.EvenRows
import BinomialPowerSums.OddOrders

/-!
# Excluding first-order recurrences for even ordinary powers

The reductions in `EvenRows` distinguish the two primes-indexed rows after
one division by `p`. The resulting two equations differ by a determinant
`(r-1) * 2^r - 2*r`, which vanishes at the central binomial case `r = 2`.
-/

namespace BinomialPowerSums

open Finset Filter Polynomial ArithmeticTransfer

/-- A prime-square congruence identifies the first divided prime-row sample. -/
theorem tracks_divided (x : ℕ → ℕ) (c : ℤ)
    (h : ∀ᶠ p in atTop, p.Prime → (x p : ZMod (p^2)) = (p : ZMod (p^2))*(c : ZMod (p^2))) :
    Tracks (fun p => (x p : ℚ)/(p : ℚ)) (c : ℚ) := by
  filter_upwards [h] with p hp hprime
  let : Fact p.Prime := ⟨hprime⟩
  have hd : ((p^2 : ℕ) : ℤ) ∣ ((x p : ℕ) : ℤ) - p*c := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [hp hprime]
  obtain ⟨z,hz⟩ := hd
  have he : (x p : ℚ) - (p : ℚ)*(c : ℚ) = (p : ℚ)^2 * (z : ℚ) := by exact_mod_cast hz
  have hn : (p : ℚ) ≠ 0 := by exact_mod_cast hprime.ne_zero
  have hr : (x p : ℚ)/(p : ℚ) - (c : ℚ) = (p : ℚ)*(z : ℚ) := by
    field_simp
    linear_combination he
  rw [hr, padicNorm.mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _))
    (padicNorm.padicNorm_p_lt_one hprime.one_lt)

private theorem transfer_pair (P Q : ℂ[X]) {t x y : ℕ → ℚ} {s a b : ℚ}
    (ht : Tracks t s) (hx : Tracks x a) (hy : Tracks y b)
    (hz : ∀ᶠ p in atTop, p.Prime → P.eval (t p : ℂ)*(x p : ℂ) + Q.eval (t p : ℂ)*(y p : ℂ) = 0) :
    P.eval (s : ℂ)*(a : ℂ) + Q.eval (s : ℂ)*(b : ℂ) = 0 := by
  let Cfs (i : Fin 2) := if i=0 then P else Q
  let seqs (i : Fin 2) := if i=0 then x else y
  let vals (i : Fin 2) := if i=0 then a else b
  have h (i : Fin 2) : Tracks (seqs i) (vals i) := by fin_cases i <;> simp [seqs, vals, hx, hy]
  have H : ∀ᶠ p in atTop, p.Prime → ∑ i, (Cfs i).eval (t p : ℂ)*(seqs i p : ℂ) = 0 := by
    simpa [Fin.sum_univ_two, Cfs, seqs] using hz
  simpa [Cfs, vals, Fin.sum_univ_two] using transfer_samples Cfs ht h H

private theorem specialize_even {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c : ℤ)
    (H : ∀ᶠ p in atTop, p.Prime → (ordinary r (s*p-1) : ZMod (p^2)) =
      (p : ZMod (p^2))*(c : ZMod (p^2))) {N : ℕ} (P Q : ℂ[X])
    (h : ∀ n ≥ N, P.eval (n : ℂ)*(ordinary r n : ℂ) + Q.eval (n : ℂ)*(ordinary r (n+1) : ℂ) = 0) :
    Q.IsRoot (-1) ∧ ∀ B : ℂ[X], Q = (X - C (-1))*B →
      P.eval (-1)*(c : ℂ) + B.eval (-1)*((s : ℂ)*(ordinary r s : ℂ)) = 0 := by
  let n (p : ℕ) := s*p-1
  let g (p : ℕ) : ℚ := (ordinary r (n p) : ℚ)/p
  have hpos (p : ℕ) (hp : p.Prime) : 1 ≤ s*p := Nat.mul_pos hs hp.pos
  have ht : Tracks (fun p => (n p : ℚ)) (-1) := by
    simpa only [Int.cast_natCast, Int.cast_neg, Int.cast_one] using
      (tracks_of_residues (fun p => (n p : ℤ)) (-1) (by
        filter_upwards [] with p hp
        simp [n, Nat.cast_sub (hpos p hp)]))
  have hg : Tracks g (c : ℚ) := tracks_divided _ c H
  have hnext : Tracks (fun p => (ordinary r (n p+1) : ℚ)) (ordinary r s : ℚ) := by
    apply tracks_of_residues (fun p => (ordinary r (n p+1) : ℤ)) (ordinary r s : ℤ)
    filter_upwards [] with p hp
    have hn : n p+1 = p*s+0 := by dsimp [n]; rw [Nat.sub_add_cancel (hpos p hp), mul_comm]
    simp only [Int.cast_natCast, hn]
    rw [ordinary_lucas hp hr s 0 hp.pos, ordinary_zero, Nat.cast_one, mul_one]
  have tail : ∀ᶠ p : ℕ in atTop, N ≤ n p := by
    filter_upwards [eventually_ge_atTop (N+1)] with p hp
    have hsp : p ≤ s*p := by simpa only [one_mul] using Nat.mul_le_mul_right p (show 1 ≤ s from hs)
    dsimp [n]; omega
  have hraw := transfer_pair P Q ht (hg.mul Tracks.prime) hnext (by
    filter_upwards [tail] with p hp hprime
    have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hprime.ne_zero
    simpa [g, hp'] using h (n p) hp)
  have hne : (ordinary r s : ℂ) ≠ 0 := by exact_mod_cast (ordinary_pos r s).ne'
  constructor
  · have hz : Q.eval (-1)*(ordinary r s : ℂ) = 0 := by simpa using hraw
    exact (mul_eq_zero.mp hz).resolve_right hne
  · intro B hB
    have he := transfer_pair P B ht hg ((Tracks.const (s : ℚ)).mul hnext) (by
      filter_upwards [tail] with p hp hprime
      have hz := h (n p) hp
      rw [hB] at hz
      have hidx : ((n p : ℕ) : ℂ) + 1 = (s : ℂ)*(p : ℂ) := by
        exact_mod_cast Nat.sub_add_cancel (hpos p hprime)
      have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hprime.ne_zero
      dsimp [g]
      push_cast
      simp only [eval_mul, eval_sub, eval_X, eval_C, sub_neg_eq_add, hidx] at hz
      field_simp
      linear_combination hz)
    simpa using he

private theorem even_first_order_roots {r : ℕ} (hr : Even r) (h3 : 3 ≤ r) (P Q : ℂ[X]) {N : ℕ}
    (h : ∀ n ≥ N, P.eval (n : ℂ)*(ordinary r n : ℂ) + Q.eval (n : ℂ)*(ordinary r (n+1) : ℂ) = 0) :
    P.IsRoot (-1) ∧ Q.IsRoot (-1) := by
  have h1 := specialize_even (s := 1) (by omega : 0 < r) (by decide) (1-(r : ℤ)) (by
    filter_upwards [] with p hp; simpa using ordinary_even_pred_prime hp hr) P Q h
  have h2 := specialize_even (s := 2) (by omega : 0 < r) (by decide) (2*(1-2*(r : ℤ))) (by
    filter_upwards [eventually_gt_atTop 2] with p hp hprime
    simpa [mul_assoc, mul_left_comm, mul_comm] using ordinary_even_pred_twice_prime hprime (by omega) hr) P Q h
  obtain ⟨B,hB⟩ := dvd_iff_isRoot.2 h1.1
  have ha := h1.2 B hB
  have hb := h2.2 B hB
  have he : ordinary r 2 = 2 + 2^r := by simp [ordinary, sum_range_succ]; omega
  simp only [ordinary_at_one, Nat.cast_ofNat, Int.cast_sub, Int.cast_one, Int.cast_natCast,
    Nat.cast_one, one_mul] at ha
  simp only [he, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Int.cast_mul, Int.cast_ofNat,
    Int.cast_sub, Int.cast_one, Int.cast_natCast] at hb
  have hz : (((r : ℂ)-1)*2^r - 2*r) * P.eval (-1) = 0 := by
    linear_combination hb - (2+(2 : ℂ)^r)*ha
  have lt : (4 : ℕ) < 2^r := by
    simpa using (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 2 < r))
  have hpos : 0 < ((r : ℤ)-1)*2^r - 2*r := by
    have hl : (4 : ℤ) < 2^r := by exact_mod_cast lt
    have hr' : 3 ≤ (r : ℤ) := by exact_mod_cast h3
    nlinarith [mul_nonneg (by linarith : 0 ≤ (r : ℤ)-1) (by linarith : 0 ≤ (2 : ℤ)^r-4)]
  have hn : ((r : ℂ)-1)*2^r - 2*r ≠ 0 := by exact_mod_cast hpos.ne'
  exact ⟨(mul_eq_zero.mp hz).resolve_left hn, h1.1⟩

/-- There is no complex polynomial-coefficient recurrence of width one for any
ordinary binomial power sum of exponent three or greater. -/
theorem ordinary_no_order_one {r : ℕ} (h3 : 3 ≤ r) :
    ¬ HasPolynomialRecurrence (fun n => (ordinary r n : ℂ)) 1 := by
  rcases Nat.even_or_odd r with he | ho
  · rintro ⟨p, hp, _, N, h⟩
    apply hp
    apply first_order_zero_of_shared_root (fun n => (ordinary r n : ℂ)) N
      (fun A B h => even_first_order_roots he h3 A B h) (p 0) (p 1)
    intro n hn
    simpa [Finset.sum_range_succ] using h n hn
  · exact ordinary_odd_no_order_one ho h3

end BinomialPowerSums
