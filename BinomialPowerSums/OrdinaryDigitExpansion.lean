import BinomialPowerSums.DigitRationalFunctions
import BinomialPowerSums.TaylorTracking
import BinomialPowerSums.OddOrders

/-! # Prime-adic reverse transfer for ordinary polynomial recurrences

After lower Taylor coefficients vanish for each digit block, divide the
actual recurrence at `pa+b` by `p^d`. The columns outside the good blocks
are multiples of `p^r`, so for `d<r` they vanish in the prime specialization.
-/

namespace BinomialPowerSums.OrdinaryDigitExpansion

open Polynomial Finset Filter ArithmeticTransfer

private def goodSum (r p a b : ℕ) : ℕ :=
  ∑ j ∈ range (a+1), ∑ t ∈ range (b+1), ((p*a+b).choose (p*j+t))^r

private def leftover (r p a b : ℕ) : ℤ := (ordinary r (p*a+b) : ℤ)-goodSum r p a b

private theorem leftover_tracks (r a b d : ℕ) (hd : d<r) :
    Tracks (fun p => (leftover r p a b : ℚ)/(p:ℚ)^d) 0 := by
  filter_upwards [eventually_gt_atTop b] with p hb hp
  let : Fact p.Prime := ⟨hp⟩
  have hdiv : ((p^r : ℕ):ℤ) ∣ leftover r p a b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [leftover,goodSum,ordinary_mod_good_columns hp (by omega : 0<r) a b hb]
  have hsub : ((p^(d+1):ℕ):ℤ) ∣ ((p^r:ℕ):ℤ) := by exact_mod_cast pow_dvd_pow p hd
  obtain ⟨z,hz⟩ := hsub.trans hdiv
  have he : (leftover r p a b : ℚ)=(p:ℚ)^(d+1)*(z:ℚ) := by exact_mod_cast hz
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ht : (leftover r p a b : ℚ)/(p:ℚ)^d=(p:ℚ)*(z:ℚ) := by rw [he,pow_succ]; field_simp
  rw [sub_zero,ht,padicNorm.mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _))
    (padicNorm.padicNorm_p_lt_one hp.one_lt)

/-- The high-digit binomial factor has its Lucas value at large primes. -/
theorem high_tracks (a j r : ℕ) :
    Tracks (fun p => ((p*a).choose (p*j) : ℚ)^r) ((a.choose j : ℚ)^r) := by
  apply Tracks.pow
  apply tracks_of_residues (fun p => ((p*a).choose (p*j) : ℤ)) (a.choose j : ℤ)
  filter_upwards [] with p hp
  let : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p*a) (k:=p*j)
  simp only [Int.cast_natCast]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  simpa [hp.pos] using h

private theorem goodSum_eq (r p a b : ℕ) :
    (goodSum r p a b : ℚ) = ∑ j : Fin (a+1), ((p*a).choose (p*j.val) : ℚ)^r*
      ∑ t ∈ range (b+1), (b.choose t : ℚ)^r*digitValue a j.val r b t p := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((p*a).choose (p*j) : ℚ)^r *
    ∑ t ∈ range (b+1), (b.choose t : ℚ)^r*digitValue a j r b t p) (a+1)]
  simp only [goodSum,Nat.cast_sum,Nat.cast_pow,mul_sum]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro t ht
  rw [choose_digit_factorization p a j b t (mem_range_succ_iff.mp hj) (mem_range_succ_iff.mp ht)]
  simp only [digitValue,mul_pow]
  ring

private theorem array_reindex {m : ℕ} (P : Fin (m+1) → ℚ[X]) (r p a b : ℕ) :
    ∑ j : Fin (a+1), ((p*a).choose (p*j.val) : ℚ)^r*residualValue P r b a j p =
      ∑ i, (P i).eval ((b:ℚ)+(a:ℚ)*p)*(goodSum r p a (b+i.val) : ℚ) := by
  let high (j : Fin (a+1)) := ((p*a).choose (p*j.val) : ℚ)^r
  let coef (i : Fin (m+1)) := (P i).eval ((b:ℚ)+(a:ℚ)*p)
  let low (i : Fin (m+1)) (j : Fin (a+1)) := ∑ t ∈ range (b+i.val+1),
    ((b+i.val).choose t : ℚ)^r*digitValue a j.val r (b+i.val) t p
  change (∑ j,high j*∑ i,coef i*low i j) = ∑ i,coef i*(goodSum r p a (b+i.val) : ℚ)
  simp_rw [mul_sum, mul_left_comm (high _) (coef _)]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,goodSum_eq]

/-- Coefficientwise reverse transfer from an actual ordinary recurrence
after all lower coefficients of its digit residual have vanished. -/
theorem weighted_digit_residual_zero {m r : ℕ} (P : Fin (m+1) → ℚ[X])
    (hrec : ∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n:ℚ)*(ordinary r (n+i.val) : ℚ)=0)
    (a b d : ℕ) (ha : 0<a) (hd : d<r)
    (hlo : ∀ j ≤ a, ∀ e<d, PowerSeries.coeff e (digitResidual P r b a j)=0) :
    ∑ j ∈ range (a+1), (a.choose j : ℚ)^r * PowerSeries.coeff d (digitResidual P r b a j) = 0 := by
  have h1 (j : Fin (a+1)) := high_tracks a j.val r
  have h2 (j : Fin (a+1)) :
      Tracks (fun p => residualValue P r b a j.val p/(p:ℚ)^d)
        (PowerSeries.coeff d (digitResidual P r b a j.val)) := by
    have hj : j.val≤a := by omega
    obtain ⟨A,B,hb,hf,hv⟩ := digitResidual_realization P r b a j.val hj
    exact tracks_of_taylor_vanishing A B _ _ d hb hf (Eventually.of_forall (fun p _ => hv p)) (hlo j.val hj)
  have h3 (i : Fin (m+1)) : Tracks (fun p : ℕ => (P i).eval ((b:ℚ)+(a:ℚ)*p)) ((P i).eval (b:ℚ)) := by
    have hp := tracks_polynomial ((P i).comp (Polynomial.C (b:ℚ)+Polynomial.C (a:ℚ)*Polynomial.X))
    convert hp using 1
    · funext p; simp
    · simp
  have hL := Tracks.sum (fun j => (h1 j).mul (h2 j))
  have hR := Tracks.sum (fun i => (h3 i).mul (leftover_tracks r a (b+i.val) d hd))
  have he := (hL.add hR).zero_of_eventually_zero (by
    obtain ⟨N,hN⟩ := eventually_atTop.mp hrec
    filter_upwards [eventually_ge_atTop N] with p hp _
    have hpa : p ≤ p*a := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left p ha
    have hn := hN (p*a+b) (by omega)
    change (∑ j : Fin (a+1), ((p*a).choose (p*j.val) : ℚ)^r*(residualValue P r b a j.val p/(p:ℚ)^d)) +
        (∑ i, (P i).eval ((b:ℚ)+(a:ℚ)*p)*((leftover r p a (b+i.val) : ℚ)/(p:ℚ)^d)) = 0
    simp_rw [← mul_div_assoc,← Finset.sum_div]
    rw [← add_div,array_reindex,← sum_add_distrib]
    have hgood (i : Fin (m+1)) :
        (goodSum r p a (b+i.val) : ℚ) + (leftover r p a (b+i.val) : ℚ) = (ordinary r (p*a+(b+i.val)) : ℚ) := by
      simp [leftover]
    simp_rw [←mul_add,hgood]
    have hb : (b:ℚ)+(a:ℚ)*p = ((p*a+b : ℕ):ℚ) := by push_cast; ring
    simp only [hb, ← Nat.add_assoc,hn,zero_div])
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => (a.choose j : ℚ)^r * PowerSeries.coeff d (digitResidual P r b a j)) (a+1)]
  simpa using he

end BinomialPowerSums.OrdinaryDigitExpansion
