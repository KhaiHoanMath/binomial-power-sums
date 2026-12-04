import BinomialPowerSums.SignedMobius
import BinomialPowerSums.TaylorTracking
import Mathlib.Data.Nat.Choose.Dvd

/-! # Separating homogeneous signed moments on the sparse rows above a prime -/

namespace BinomialPowerSums.SignedMobius

open Finset Polynomial Filter ArithmeticTransfer OrdinaryDigitExpansion

private def value (d : ℕ) (q : ℕ → ℚ) (a x : ℤ) : ℚ :=
  ∑ h ∈ range (d/2+1), q (2*h) * ((a^(d-2*h)*x^(2*h) : ℤ) : ℚ)

private theorem value_neg (d : ℕ) (q : ℕ → ℚ) (a x : ℤ) :
    value d q a (-x) = value d q a x := by
  simp [value,Even.neg_pow (even_two_mul _)]

private def term (r d : ℕ) (q : ℕ → ℚ) (p j : ℕ) : ℚ :=
  (-1:ℚ)^j * ((p+1).choose j : ℚ)^r * value d q (p+1) (2*(j:ℤ)-(p+1))

private def good (p : ℕ) : Finset ℕ := {0,1,p,p+1}

private noncomputable def residual (r d : ℕ) (q : ℕ → ℚ) : ℚ[X] :=
  form d q (X+1) (X+1) - (X+1)^r * form d q (X+1) (X-1)

private theorem eval_residual (r d : ℕ) (q : ℕ → ℚ) (p : ℕ) :
    (residual r d q).eval (p:ℚ) =
      value d q (p+1) (p+1) - ((p:ℚ)+1)^r * value d q (p+1) (p-1) := by
  simp [residual,form,value,Polynomial.eval_finsetSum,mul_assoc]

private theorem good_sum (r d p : ℕ) (q : ℕ → ℚ) (hp : p.Prime) (hlarge : 2 < p) :
    ∑ j ∈ good p, term r d q p j = 2*(residual r d q).eval (p:ℚ) := by
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hp0 : p ≠ 0 := by omega
  have hp1 : p ≠ 1 := by omega
  have hh : (-1:ℚ)^p = -1 := ho.neg_one_pow
  have he : (-1:ℚ)^(p+1) = 1 := by simp [pow_succ,hh]
  have hxp : 2*(p:ℤ)-((p:ℤ)+1) = (p:ℤ)-1 := by ring
  have hxlast : 2*((p:ℤ)+1)-((p:ℤ)+1) = (p:ℤ)+1 := by ring
  have H₀ := value_neg d q (p+1) (p+1)
  have H₁ := value_neg d q (p+1) (p-1)
  simp [good,term,hp0.symm,hp1.symm,hp.ne_zero,hh,he,hxp,hxlast,eval_residual]
  ring_nf at H₀ H₁ ⊢
  rw [H₀,H₁]
  ring

private theorem off_tracks (r d e : ℕ) (he : e<r) (q : ℕ → ℚ) :
    Tracks (fun p => (∑ j ∈ range (p+2) \ good p, term r d q p j)/(p:ℚ)^e) 0 := by
  have hh (h : Fin (d/2+1)) := (Tracks.const (q (2*h.val))).integral
  filter_upwards [eventually_gt_atTop 2,Filter.eventually_all.mpr hh] with p hlarge hc hp
  let : Fact p.Prime := ⟨hp⟩
  rw [sub_zero,Finset.sum_div]
  apply padicNorm.sum_lt' _ zero_lt_one
  intro j hj
  obtain ⟨hj,hbad⟩ := mem_sdiff.mp hj
  have hjp := mem_range.mp hj
  simp [good] at hbad
  have hd := hp.dvd_choose (show j<p by omega) (show p+1-j<p by omega) (show p≤p+1 by omega)
  obtain ⟨z,hz⟩ := (pow_dvd_pow p (show e+1≤r by omega)).trans (pow_dvd_pow_of_dvd hd r)
  have hcast : ((p+1).choose j:ℚ)^r=(p:ℚ)^(e+1)*(z:ℚ) := by exact_mod_cast hz
  have hpq : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  have ht : term r d q p j/(p:ℚ)^e = (p:ℚ)*
      ((((-1:ℤ)^j*(z:ℤ)):ℤ):ℚ)*value d q (p+1) (2*(j:ℤ)-(p+1)) := by
    simp only [term,hcast,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,pow_succ]
    field_simp
  have hv : padicNorm p (value d q (p+1) (2*(j:ℤ)-(p+1))) ≤ 1 := by
    apply padicNorm.sum_le' _ zero_le_one
    intro h hh'
    rw [padicNorm.mul]
    exact mul_le_one₀ (hc ⟨h,mem_range.mp hh'⟩ hp) (padicNorm.nonneg _) (padicNorm.of_int _)
  rw [ht,padicNorm.mul,padicNorm.mul]
  exact lt_of_le_of_lt ((mul_le_of_le_one_right (mul_nonneg (padicNorm.nonneg _) (padicNorm.nonneg _)) hv).trans
    (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _))) (padicNorm.padicNorm_p_lt_one hp.one_lt)

/-- The four columns at indices 0, 1, p, and p+1 determine the homogeneous
moment polynomial to order r at zero. All other binomial coefficients in the
row are divisible by p. -/
theorem signed_rows_divisibility (r d : ℕ) (q : ℕ → ℚ)
    (hz : ∀ A : ℕ, 0<A → ∑ j ∈ range (2*A+1), (-1:ℚ)^j*((2*A).choose j:ℚ)^r *
      (∑ h ∈ range (d/2+1), q (2*h)*(2*A:ℚ)^(d-2*h)*(2*(j:ℚ)-2*A)^(2*h))=0) :
    X^r ∣ form d q (X+1) (X+1) - (X+1)^r * form d q (X+1) (X-1) := by
  let E := residual r d q
  change X^r ∣ E
  apply X_pow_dvd_iff.mpr
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hzero (i : ℕ) (hi : i<k) : PowerSeries.coeff i (E : PowerSeries ℚ) = 0 := by
      simpa only [Polynomial.coeff_coe] using ih i hi (by omega)
    have ht := tracks_of_taylor_vanishing E 1 (E:PowerSeries ℚ) (fun p:ℕ => E.eval (p:ℚ)) k
      (by simp) (by simp) (by simp) hzero
    have hb := off_tracks r d k hk q
    have h := (((Tracks.const 2).mul ht).add hb).zero_of_eventually_zero (by
      filter_upwards [eventually_gt_atTop 2] with p hlarge hp
      rw [← mul_div_assoc,← add_div,← good_sum r d p q hp hlarge]
      have hs : good p ⊆ range (p+2) := by
        intro j hj
        simp [good] at hj
        rcases hj with h|h|h|h <;> subst j <;> simp
      rw [add_comm,Finset.sum_sdiff hs]
      have ho : Odd p := hp.odd_of_ne_two (by omega)
      obtain ⟨s,hs⟩ := ho
      have ha : p+1=2*(s+1) := by omega
      have H := hz (s+1) (by omega)
      have hcast : (p:ℚ)+1=2*((s:ℚ)+1) := by exact_mod_cast ha
      have hrow : ∑ j ∈ range (p+2),term r d q p j=0 := by
        simpa only [term,value,Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_sub,Int.cast_ofNat,
          Int.cast_natCast,Int.cast_one,mul_assoc,hcast,ha, show p+2=2*(s+1)+1 by omega,Nat.cast_add,Nat.cast_one] using H
      rw [hrow,zero_div])
    simpa only [Polynomial.coeff_coe,add_zero,mul_eq_zero,OfNat.ofNat_ne_zero,false_or] using h

/-- The signed centered moments on positive even rows separate homogeneous
even polynomials in every degree below r−1. -/
theorem coefficients_zero_of_signed_rows (r d : ℕ) (hd : d+1<r) (q : ℕ → ℚ)
    (hz : ∀ A : ℕ, 0<A → ∑ j ∈ range (2*A+1), (-1:ℚ)^j*((2*A).choose j:ℚ)^r *
      (∑ h ∈ range (d/2+1), q (2*h)*(2*A:ℚ)^(d-2*h)*(2*(j:ℚ)-2*A)^(2*h))=0)
    (h : ℕ) (hh : 2*h≤d) : q (2*h)=0 :=
  coefficients_zero hd q (signed_rows_divisibility r d q hz) h hh

end BinomialPowerSums.SignedMobius
