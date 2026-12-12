import BinomialPowerSums.SeedLogBound
import BinomialPowerSums.SeedCartierTransfer
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Derivative

/-! # Transfer of rationality of the logarithmic derivative

For an integral series `f` with Lucas congruences, its integral logarithmic
derivative `g` reduces to `A'/A` for the digit polynomial `A`. A polynomial
relation for `g` then gives an identical rationality certificate at every
sufficiently large prime, which lifts coefficient by coefficient to ℤ.
-/

namespace BinomialPowerSums.LucasRelations
open PowerSeries Filter
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

/-- Formal differentiation commutes with change of coefficients. -/
theorem derivative_base_change {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : R⟦X⟧) :
    map φ (derivative R f) = derivative S (map φ f) := by
  ext n
  simp [coeff_derivative]

private theorem choose_leading (g : ℤ⟦X⟧) {d : ℕ} (P : Fin (d+1) → Polynomial ℤ)
    (hne : ∃ i, P i ≠ 0) (hP : ∑ i, (P i : ℤ⟦X⟧) * g ^ i.val = 0) :
    ∃ e : ℕ, ∃ Q : Fin (e+1) → Polynomial ℤ, Q (Fin.last e) ≠ 0 ∧
      ∑ i, (Q i : ℤ⟦X⟧) * g ^ i.val = 0 := by
  induction d with
  | zero =>
    obtain ⟨i,hi⟩ := hne
    exact ⟨0,P,by rwa [show Fin.last 0 = i from Fin.ext (by omega)],hP⟩
  | succ d ih =>
    by_cases hl : P (Fin.last (d+1)) = 0
    · rw [Fin.sum_univ_castSucc, hl, Polynomial.coe_zero, zero_mul, add_zero] at hP
      refine ih (fun i ↦ P i.castSucc) ?_ hP
      by_contra h
      obtain ⟨i,hi⟩ := hne
      apply hi
      refine Fin.lastCases hl (fun j ↦ ?_) i
      by_contra hj
      exact h ⟨j,hj⟩
    · exact ⟨d+1,P,hl,hP⟩

theorem derivative_expand_zero {p : ℕ} (hp : p.Prime) (f : (ZMod p)⟦X⟧) :
    derivative (ZMod p) (expand p hp.ne_zero f) = 0 := by
  ext n
  rw [coeff_derivative, coeff_expand, map_zero]
  split
  · rename_i hd
    have hm : (↑n + 1 : ZMod p) = 0 := by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one]
      obtain ⟨k,hk⟩ := hd
      rw [hk, Nat.cast_mul, CharP.cast_eq_zero (ZMod p) p, zero_mul]
    rw [hm, mul_zero]
  · rw [zero_mul]

private theorem mod_p_fraction {p : ℕ} (hp : p.Prime)
    (f g : (ZMod p)⟦X⟧) (hf : constantCoeff f = 1) (hg : f * g = derivative (ZMod p) f)
    (A : Polynomial (ZMod p)) (ha : f = (A : (ZMod p)⟦X⟧) * expand p hp.ne_zero f) :
    A ≠ 0 ∧ (A : (ZMod p)⟦X⟧) * g = (A.derivative : (ZMod p)⟦X⟧) := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : f ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hf
    exact zero_ne_one hf
  have hm : (A : (ZMod p)⟦X⟧) * expand p hp.ne_zero f ≠ 0 := by rw [← ha]; exact hn
  obtain ⟨hA,he⟩ := mul_ne_zero_iff.mp hm
  refine ⟨Polynomial.coe_eq_zero_iff.not.mp hA, ?_⟩
  apply mul_right_cancel₀ he
  rw [mul_right_comm, ← ha, hg]
  have hd := congrArg (derivative (ZMod p)) ha
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_expand_zero hp,
    derivative_coe, mul_zero, zero_add, mul_comm] at hd
  exact hd

theorem lift_vanishing (z : ℤ)
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → (z : ZMod p) = 0) : z = 0 := by
  by_contra hz
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop z.natAbs))
  obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes N
  obtain ⟨he,hl⟩ := hN p hp
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp (he pp)
  have hm : p ∣ z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact hl.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hm)

/-- For a Lucas series, algebraicity of its logarithmic derivative over
ℂ(X) implies rationality over ℚ(X), with an integral certificate. -/
theorem Digits.log_rational {f : ℤ⟦X⟧} (hd : Digits f) (h0 : constantCoeff f = 1)
    (g : ℤ⟦X⟧) (hg : f * g = derivative ℤ f)
    (ha : IsAlgebraic (RatFunc ℂ) ((map (Int.castRingHom ℂ) g : ℂ⟦X⟧) : LaurentSeries ℂ)) :
    ∃ P Q : Polynomial ℤ, P ≠ 0 ∧ (P : ℤ⟦X⟧) * g = (Q : ℤ⟦X⟧) := by
  obtain ⟨e,S,hs,hS⟩ := descend g ha
  obtain ⟨d,T,ht,hT⟩ := choose_leading g S hs hS
  let P := T (Fin.last d)
  let w : ℤ⟦X⟧ := (P : ℤ⟦X⟧) * g
  have hz (n : ℕ) (hn : P.natDegree < n) : coeff n w = 0 := by
    apply lift_vanishing
    filter_upwards [hd] with p hp pp
    let : Fact p.Prime := ⟨pp⟩
    let φ := Int.castRingHom (ZMod p)
    obtain ⟨A,-,hA⟩ := hp pp
    have hf : constantCoeff (map φ f) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        h0, map_one]
    have hfg := congrArg (PowerSeries.map φ) hg
    rw [map_mul, derivative_base_change] at hfg
    obtain ⟨hne,hfrac⟩ := mod_p_fraction pp _ _ hf hfg A hA
    have he := congrArg (PowerSeries.map φ) hT
    simp only [map_sum, map_mul, map_pow, ← Polynomial.polynomial_map_coe, map_zero] at he
    obtain ⟨B,hB,hb⟩ := log_degree_bound (fun i ↦ (T i).map φ) he hne hfrac
    have hdeg : B.natDegree < n := lt_of_le_of_lt (hb.trans Polynomial.natDegree_map_le) hn
    change φ (coeff n w) = 0
    rw [← coeff_map, show w = (P : ℤ⟦X⟧) * g from rfl, map_mul,
      ← Polynomial.polynomial_map_coe, hB, Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg
  refine ⟨P,trunc (P.natDegree+1) w,ht,?_⟩
  change w = _
  ext n
  rw [Polynomial.coeff_coe, coeff_trunc]
  split
  · rfl
  · exact hz n (by omega)

end
end BinomialPowerSums.LucasRelations
