import BinomialPowerSums.PrimePowers
import Mathlib.RingTheory.PowerSeries.Substitution

/-! # The diagonal coefficient of the first-row endpoint product

Substitution by `q = 4X(1-X)` gives `1-q = (1-2X)^2`.
In degree `d`, the functional with prefactor `(1-2X)(1-X)^(-d-1)`
kills every substituted monomial of degree strictly below `d`.
This reduces the diagonal binomial sum to one binomial coefficient.
-/

namespace BinomialPowerSums.Companions

open Finset PowerSeries

noncomputable section

private abbrev U : PowerSeries ℤ := geometric 1
private abbrev V : PowerSeries ℤ := geometric 2
private abbrev q : PowerSeries ℤ := 4 * X * (1-X)
private abbrev pref (d : ℕ) : PowerSeries ℤ := (1-2*X) * U^(d+1)

private theorem U_cancel : U*(1-X) = 1 := by simpa using geometric_mul_one_sub (1 : ℤ)
private theorem V_cancel : V*(1-2*X) = 1 := by simpa using geometric_mul_one_sub (2 : ℤ)

private theorem diagonal_kernel (m : ℕ) :
    coeff m (pref m) = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp [pref, U, coeff_zero_eq_constantCoeff_apply]
  | succ m =>
    have h : (m+1+(m+1)).choose (m+1) = 2 * (m+1+m).choose (m+1) := by
      rw [show m+1+(m+1) = (m+1+m)+1 by omega, Nat.choose_succ_succ']
      rw [Nat.choose_symm_of_eq_add (a := m) (b := m+1) (by omega : m+1+m=m+(m+1))]
      omega
    have hid : pref (m+1) = U^((m+1)+1) - X*(U^((m+1)+1)) - X*(U^((m+1)+1)) := by
      unfold pref
      ring
    rw [hid]
    simp only [map_sub, coeff_succ_X_mul, U, coeff_geometric_pow, one_pow,
      one_mul, Nat.succ_ne_zero, if_false]
    exact_mod_cast (by omega : ((m+1+(m+1)).choose (m+1) : ℤ) -
      (m+1+m).choose (m+1) - (m+1+m).choose (m+1) = 0)

private theorem diagonal_monomial {d n : ℕ} (hn : n ≤ d) :
    coeff d (pref d * q^n) = if n=d then (4:ℤ)^n else 0 := by
  have hU : U^(d+1) = U^(d-n+1) * U^n := by
    rw [← pow_add, show d-n+1+n = d+1 by omega]
  have he : pref d * q^n = C ((4:ℤ)^n) * (X^n * pref (d-n)) := by
    simp only [pref, q, hU, mul_pow, map_pow, map_ofNat]
    calc
      _ = (4:PowerSeries ℤ)^n * (X^n*((1-2*X)* U^(d-n+1))) * (U*(1-X))^n := by
        rw [mul_pow U]; ring
      _ = _ := by rw [U_cancel, one_pow, mul_one]
  rw [he, coeff_C_mul, coeff_X_pow_mul', if_pos hn, diagonal_kernel]
  by_cases h : n = d <;> simp [h, show d - n = 0 ↔ n = d by omega]

private theorem quadratic_substitution (d : ℕ) (f : PowerSeries ℤ) :
    coeff d (pref d * f.subst q) = 4^d * coeff d f := by
  have hq : HasSubst q := HasSubst.of_constantCoeff_zero (by change constantCoeff q = 0; simp [q])
  let ev : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ := substAlgHom hq
  have hX : ev X = q := substAlgHom_X hq
  let T : PowerSeries ℤ := ∑ n ∈ range (d+1), C (coeff n f)*X^n
  have ht : X^(d+1) ∣ f - T := by
    rw [X_pow_dvd_iff]
    intro n hn
    simp only [T, map_sub, map_sum, coeff_C_mul_X_pow]
    simp [mem_range.mpr hn]
  obtain ⟨g, hg⟩ := ht
  have hh : X^(d+1) ∣ pref d * (ev f - ev T) := by
    have h' := congrArg ev hg
    simp only [map_sub, map_mul, map_pow, hX] at h'
    rw [h']
    refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ?_ _) _
    exact pow_dvd_pow_of_dvd (by exact ⟨4*(1-X), by unfold q; ring⟩) _
  have hd := (X_pow_dvd_iff.mp hh) d (by omega)
  rw [mul_sub, map_sub, sub_eq_zero] at hd
  rw [← coe_substAlgHom hq]
  change coeff d (pref d * ev f) = _
  rw [hd]
  have hT : ev T = ∑ n ∈ range (d+1), C (coeff n f)*q^n := by
    unfold T
    simp only [map_sum, map_mul, map_pow, hX]
    apply Finset.sum_congr rfl
    intro n _
    have hC : ev (C (coeff n f)) = C (coeff n f) := by
      simpa only [← PowerSeries.C_eq_algebraMap] using ev.commutes (coeff n f)
    rw [hC]
  rw [hT, Finset.mul_sum, map_sum]
  have hterm (n : ℕ) (hn : n ∈ range (d+1)) :
      coeff d (pref d * (C (coeff n f) * q^n)) =
        if n=d then coeff n f * 4^n else 0 := by
    rw [show pref d * (C (coeff n f) * q^n) = C (coeff n f) * (pref d * q^n) by ring,
      coeff_C_mul, diagonal_monomial (mem_range_succ_iff.mp hn)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  simp [mul_comm]

/-- The endpoint coefficient at the borderline exponent of the seed lemma. -/
theorem endpoint_diagonal (j : ℕ) :
    coeff (2*j) (geometric (2:ℤ)^(2*j+1) * geometric (1:ℤ)^(2*j+1)) =
      (4:ℤ)^(2*j) * ((3*j).choose j : ℤ) := by
  have hq : HasSubst q := HasSubst.of_constantCoeff_zero (by change constantCoeff q = 0; simp [q])
  let ev : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ := substAlgHom hq
  have hqu : ev U * (1-q) = 1 := by
    have h := congrArg ev U_cancel
    simpa only [map_mul, map_sub, map_one, show ev X = q from substAlgHom_X hq] using h
  have hqv : V^2 * (1-q) = 1 := by
    rw [show 1-q = (1-2*X)^2 by unfold q; ring, ← mul_pow, V_cancel, one_pow]
  have hchange : ev U = V^2 := by
    calc
      _ = ev U * (V^2 * (1-q)) := by rw [hqv, mul_one]
      _ = V^2 * (ev U * (1-q)) := by ring
      _ = _ := by rw [hqu, mul_one]
  have hcancel : (1-2*X)*V^(2*(j+1)) = V^(2*j+1) := by
    rw [show 2*(j+1) = (2*j+1)+1 by omega, pow_succ]
    calc
      _ = V^(2*j+1) * (V*(1-2*X)) := by ring
      _ = _ := by rw [V_cancel, mul_one]
  have hrewrite : pref (2*j) * (U^(j+1)).subst q = V^(2*j+1)*U^(2*j+1) := by
    rw [← coe_substAlgHom hq]
    change pref (2*j) * ev (U^(j+1)) = _
    rw [map_pow, hchange, ← pow_mul]
    calc
      _ = ((1-2*X)*V^(2*(j+1)))*U^(2*j+1) := by unfold pref; ring
      _ = _ := by rw [hcancel]
  have hh := quadratic_substitution (2*j) (U^(j+1))
  rw [hrewrite] at hh
  simpa only [U, V, coeff_geometric_pow, one_pow, one_mul,
    show j+2*j=3*j by omega] using hh

end

end BinomialPowerSums.Companions
