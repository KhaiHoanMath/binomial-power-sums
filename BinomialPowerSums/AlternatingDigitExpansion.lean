import BinomialPowerSums.OrdinaryDigitExpansion
import BinomialPowerSums.AlternatingDigitFactors

/-! Prime-digit reverse transfer for the signed even binomial rows. -/

namespace BinomialPowerSums.AlternatingDigitExpansion

open Polynomial Finset Filter ArithmeticTransfer
open OrdinaryDigitExpansion (digitValue RationalRealization high_tracks choose_digit_factorization)

private def goodSum (r p a b : ℕ) : ℤ :=
  ∑ j ∈ range (2*a+1), ∑ t ∈ range (2*b+1),
    (-1:ℤ)^(a+j)*(-1:ℤ)^(b+t)*((p*(2*a)+2*b).choose (p*j+t):ℤ)^r

private def leftover (r p a b : ℕ) : ℤ := alternating r (p*a+b)-goodSum r p a b

private theorem goodSum_mod {r p a b : ℕ} (hp : p.Prime) (hop : Odd p) (hr : 0<r) (hb : 2*b<p) :
    (alternating r (p*a+b) : ZMod (p^r)) = (goodSum r p a b : ZMod (p^r)) := by
  let : Fact p.Prime := ⟨hp⟩
  let f (k : ℕ) : ZMod (p^r) := (-1)^(p*a+b) * (-1)^k * ((p*(2*a)+2*b).choose k : ZMod (p^r))^r
  have hlen : 2*(p*a+b) = p*(2*a)+2*b := by ring
  have hsum : (alternating r (p*a+b) : ZMod (p^r)) = ∑ k ∈ range (p*(2*a+1)), f k := by
    simp only [alternating, Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, mul_sum, hlen]
    simp only [← @mul_assoc (ZMod (p^r))]
    change (∑ k ∈ range (p*(2*a)+2*b+1), f k) = _
    apply sum_subset (range_mono (by rw [Nat.mul_succ]; omega))
    intro k _ hk
    have hk' : p*(2*a)+2*b < k := by simp only [mem_range] at hk; omega
    simp [f, Nat.choose_eq_zero_of_lt hk', zero_pow hr.ne']
  rw [hsum, sum_blocks]
  simp only [goodSum, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  apply sum_congr rfl
  intro j _
  calc
    (∑ t ∈ range p, f (p*j+t)) = ∑ t ∈ range (2*b+1), f (p*j+t) := by
      symm
      apply sum_subset (range_mono (by omega))
      intro t ht hbt
      have ht' := mem_range.mp ht
      have hb' : 2*b<t := by simp only [mem_range] at hbt; omega
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p*(2*a)+2*b) (k := p*j+t)
      rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt ht',
        Nat.choose_eq_zero_of_lt hb',zero_mul] at h
      have hz := (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow_of_dvd (Nat.modEq_zero_iff_dvd.mp h) r)
      simp only [Nat.cast_pow] at hz
      simp [f,hz]
    _ = _ := by
      apply sum_congr rfl
      intro t _
      simp only [f, pow_add, pow_mul, hop.neg_one_pow]
      ring

private theorem leftover_tracks (r a b d : ℕ) (hd : d<r) :
    Tracks (fun p => (leftover r p a b : ℚ)/(p:ℚ)^d) 0 := by
  filter_upwards [eventually_gt_atTop (2*b), eventually_gt_atTop 2] with p hb h2 hp
  let : Fact p.Prime := ⟨hp⟩
  have hdiv : ((p^r : ℕ):ℤ) ∣ leftover r p a b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [leftover,goodSum_mod hp (hp.odd_of_ne_two (by omega)) (by omega : 0<r) hb]
  have hsub : ((p^(d+1):ℕ):ℤ) ∣ ((p^r:ℕ):ℤ) := by exact_mod_cast pow_dvd_pow p hd
  obtain ⟨z,hz⟩ := hsub.trans hdiv
  have he : (leftover r p a b : ℚ)=(p:ℚ)^(d+1)*(z:ℚ) := by exact_mod_cast hz
  have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ht : (leftover r p a b : ℚ)/(p:ℚ)^d=(p:ℚ)*(z:ℚ) := by rw [he,pow_succ]; field_simp
  rw [sub_zero,ht,padicNorm.mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _))
    (padicNorm.padicNorm_p_lt_one hp.one_lt)

private def residualValue {m : ℕ} (P : Fin (m+1) → ℚ[X]) (r b a j p : ℕ) : ℚ :=
  ∑ i, (P i).eval ((b:ℚ)+(a:ℚ)*p) * ∑ t ∈ range (2*(b+i.val)+1),
    ((-1:ℚ)^(b+i.val+t)*((2*(b+i.val)).choose t:ℚ)^r) * digitValue ((2*a:ℕ):ℚ) j r (2*(b+i.val)) t p

private theorem residual_realization {m : ℕ} (P : Fin (m+1) → ℚ[X]) (r b a j : ℕ) (hj : j≤2*a) :
    RationalRealization (residualValue P r b a j) (digitResidual P r b (2*a:ℕ) j) := by
  apply OrdinaryDigitExpansion.RationalRealization.sum
  intro i _
  apply OrdinaryDigitExpansion.RationalRealization.mul
  · convert OrdinaryDigitExpansion.RationalRealization.poly
      ((P i).comp (Polynomial.C (b:ℚ)+Polynomial.C (((2*a:ℕ):ℚ)/2)*Polynomial.X)) using 1
    funext p
    simp
  · apply OrdinaryDigitExpansion.RationalRealization.sum
    intro t _
    exact (OrdinaryDigitExpansion.RationalRealization.const _).mul
      (OrdinaryDigitExpansion.digitSeries_realization (2*a) j hj r (2*(b+i.val)) t)

private theorem goodSum_eq (r p a b : ℕ) :
    (goodSum r p a b : ℚ) = ∑ j : Fin (2*a+1), ((-1:ℚ)^(a+j.val)*((p*(2*a)).choose (p*j.val):ℚ)^r)*
      ∑ t ∈ range (2*b+1), ((-1:ℚ)^(b+t)*((2*b).choose t:ℚ)^r)*digitValue ((2*a:ℕ):ℚ) j.val r (2*b) t p := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((-1:ℚ)^(a+j)*((p*(2*a)).choose (p*j):ℚ)^r)*
    ∑ t ∈ range (2*b+1), ((-1:ℚ)^(b+t)*((2*b).choose t:ℚ)^r)*digitValue ((2*a:ℕ):ℚ) j r (2*b) t p) (2*a+1)]
  simp only [goodSum, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, mul_sum]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro t ht
  rw [choose_digit_factorization p (2*a) j (2*b) t (mem_range_succ_iff.mp hj) (mem_range_succ_iff.mp ht)]
  simp only [digitValue,mul_pow]
  ring

private theorem array_reindex {m : ℕ} (P : Fin (m+1) → ℚ[X]) (r p a b : ℕ) :
    ∑ j : Fin (2*a+1), ((-1:ℚ)^(a+j.val)*((p*(2*a)).choose (p*j.val):ℚ)^r)*residualValue P r b a j p =
      ∑ i, (P i).eval ((b:ℚ)+(a:ℚ)*p)*(goodSum r p a (b+i.val):ℚ) := by
  let high (j : Fin (2*a+1)) := (-1:ℚ)^(a+j.val)*((p*(2*a)).choose (p*j.val):ℚ)^r
  let coef (i : Fin (m+1)) := (P i).eval ((b:ℚ)+(a:ℚ)*p)
  let low (i : Fin (m+1)) (j : Fin (2*a+1)) := ∑ t ∈ range (2*(b+i.val)+1),
    ((-1:ℚ)^(b+i.val+t)*((2*(b+i.val)).choose t:ℚ)^r)*digitValue ((2*a:ℕ):ℚ) j.val r (2*(b+i.val)) t p
  change (∑ j, high j*∑ i,coef i*low i j) = ∑ i,coef i*(goodSum r p a (b+i.val):ℚ)
  simp_rw [mul_sum,mul_left_comm (high _) (coef _)]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,goodSum_eq]

/-- Every signed prime-digit residual of a rational recurrence vanishes after taking
its signed high-row moment, once the lower Taylor coefficients vanish on each block. -/
theorem weighted_digit_residual_zero {m r : ℕ} (P : Fin (m+1) → ℚ[X])
    (hrec : ∀ᶠ n : ℕ in atTop, ∑ i, (P i).eval (n:ℚ)*(alternating r (n+i.val):ℚ)=0)
    (a b d : ℕ) (ha : 0<a) (hd : d<r)
    (hlo : ∀ j ≤ 2*a, ∀ e<d, PowerSeries.coeff e (digitResidual P r b (2*a:ℕ) j)=0) :
    ∑ j ∈ range (2*a+1), ((-1:ℚ)^(a+j)*((2*a).choose j:ℚ)^r) *
      PowerSeries.coeff d (digitResidual P r b (2*a:ℕ) j) = 0 := by
  have h1 (j : Fin (2*a+1)) := (Tracks.const ((-1:ℚ)^(a+j.val))).mul (high_tracks (2*a) j.val r)
  have h2 (j : Fin (2*a+1)) : Tracks (fun p => residualValue P r b a j.val p/(p:ℚ)^d)
      (PowerSeries.coeff d (digitResidual P r b (2*a:ℕ) j.val)) := by
    have hj : j.val ≤ 2*a := by omega
    obtain ⟨A,B,hb,hf,hv⟩ := residual_realization P r b a j.val hj
    exact OrdinaryDigitExpansion.tracks_of_taylor_vanishing A B _ _ d hb hf (Eventually.of_forall (fun p _ => hv p)) (hlo j.val hj)
  have h3 (i : Fin (m+1)) : Tracks (fun p : ℕ => (P i).eval ((b:ℚ)+(a:ℚ)*p)) ((P i).eval (b:ℚ)) := by
    have hp := OrdinaryDigitExpansion.tracks_polynomial ((P i).comp (Polynomial.C (b:ℚ)+Polynomial.C (a:ℚ)*Polynomial.X))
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
    change (∑ j : Fin (2*a+1), ((-1:ℚ)^(a+j.val)*((p*(2*a)).choose (p*j.val):ℚ)^r)*
          (residualValue P r b a j.val p/(p:ℚ)^d)) +
        (∑ i, (P i).eval ((b:ℚ)+(a:ℚ)*p)*((leftover r p a (b+i.val):ℚ)/(p:ℚ)^d)) = 0
    simp_rw [← mul_div_assoc,← Finset.sum_div]
    rw [← add_div,array_reindex,← sum_add_distrib]
    have hgood (i : Fin (m+1)) : (goodSum r p a (b+i.val):ℚ)+(leftover r p a (b+i.val):ℚ) =
        (alternating r (p*a+(b+i.val)):ℚ) := by simp [leftover]
    simp_rw [← mul_add,hgood]
    have hb : (b:ℚ)+(a:ℚ)*p = ((p*a+b:ℕ):ℚ) := by push_cast; ring
    simp only [hb, ← Nat.add_assoc,hn,zero_div])
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => ((-1:ℚ)^(a+j)*((2*a).choose j:ℚ)^r) *
    PowerSeries.coeff d (digitResidual P r b (2*a:ℕ) j)) (2*a+1)]
  simpa using he

end BinomialPowerSums.AlternatingDigitExpansion
