import BinomialPowerSums.PrimeJetWindows
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Rat.Lemmas

/-! # A denominator obstruction for the first Wronskian

Consider a prime at which the first nonintegral coefficient of `g`
occurs at index `m`. Differentiation preserves this obstruction if
`m < p`, or if `m = p` and the denominator exponent exceeds one.
Multiplication by the integral series `f` with constant term one
preserves the obstruction. The coefficients of `f' * g` are still
integral through index `m-1`.

For any fixed nonzero polynomial `Q`, its first nonzero coefficient
is a unit at every sufficiently large prime. Multiplication by `Q`
therefore only shifts the index detecting the obstruction. This also
handles a zero of `Q` at the origin.
-/

namespace BinomialPowerSums.LucasRelations

open PowerSeries Filter Finset PrimeJet
open scoped PowerSeries

private theorem integral_mul {p : ℕ} {x y : ℚ}
    (hx : denExponent p x = 0) (hy : denExponent p y = 0) :
    denExponent p (x*y) = 0 :=
  Nat.eq_zero_of_le_zero ((den_mul p x y).trans (by rw [hx, hy]))

private theorem integral_sub {p : ℕ} {x y : ℚ}
    (hx : denExponent p x = 0) (hy : denExponent p y = 0) :
    denExponent p (x-y) = 0 := by
  have hneg : denExponent p (-y) = 0 := by simpa [denExponent] using hy
  rw [sub_eq_add_neg]
  exact Nat.eq_zero_of_le_zero ((den_add p _ _).trans (by simp [hx, hneg]))

private theorem integral_derivative {p i : ℕ} {f : ℚ⟦X⟧}
    (h : denExponent p (coeff (i+1) f) = 0) :
    denExponent p (coeff i (derivative ℚ f)) = 0 := by
  rw [coeff_derivative, ← Nat.cast_succ]
  exact integral_mul h (by simp [denExponent])

private theorem integral_product {p n : ℕ} {f g : ℚ⟦X⟧}
    (hf : ∀ i ≤ n, denExponent p (coeff i f) = 0)
    (hg : ∀ i ≤ n, denExponent p (coeff i g) = 0) :
    denExponent p (coeff n (f*g)) = 0 := by
  rw [coeff_mul]
  apply Nat.eq_zero_of_le_zero
  apply den_sum
  rintro ⟨i, j⟩ hij
  have h : i+j = n := mem_antidiagonal.mp hij
  exact (integral_mul (hf i (by omega)) (hg j (by omega))).le

/-- Detect the sole term in the product with a nonintegral denominator.
The preceding coefficients of the first factor may vanish identically. -/
private theorem product_jump {p d n : ℕ} (f g : ℚ⟦X⟧)
    (hf : ∀ i, denExponent p (coeff i f) = 0)
    (hd : ∀ i < d, coeff i f = 0)
    (hg : ∀ j < n, denExponent p (coeff j g) = 0)
    (hbad : 0 < denExponent p (coeff d f * coeff n g)) :
    0 < denExponent p (coeff (d+n) (f*g)) := by
  let S := antidiagonal (d+n)
  let T (a : ℕ × ℕ) := coeff a.1 f * coeff a.2 g
  have hmem : (d,n) ∈ S := mem_antidiagonal.mpr rfl
  have hsum : denExponent p (∑ a ∈ S.erase (d,n), T a) ≤ 0 := by
    apply den_sum
    rintro ⟨i,j⟩ hij
    obtain ⟨hne, h⟩ := mem_erase.mp hij
    have heq : i+j = d+n := mem_antidiagonal.mp h
    change denExponent p (coeff i f * coeff j g) ≤ 0
    by_cases hi : i < d
    · simp [hd i hi, denExponent]
    have hj : j < n := by
      by_contra! hj
      exact hne (Prod.ext (show i = d by omega) (show j = n by omega))
    exact (integral_mul (hf i) (hg j hj)).le
  rw [coeff_mul]
  change 0 < denExponent p (∑ a ∈ S, T a)
  rw [← sum_erase_add _ T hmem, denExponent_add_eq p (lt_of_le_of_lt hsum hbad)]
  exact hbad

private theorem poly_integral (P : Polynomial ℚ) :
    ∀ᶠ p : ℕ in atTop, ∀ i, denExponent p (coeff i (P : ℚ⟦X⟧)) = 0 := by
  have h : ∀ᶠ p : ℕ in atTop, ∀ i ∈ P.support, (P.coeff i).den < p :=
    (eventually_all_finset _).mpr fun _ _ ↦ eventually_gt_atTop _
  filter_upwards [h] with p hp i
  rw [Polynomial.coeff_coe]
  by_cases hi : i ∈ P.support
  · exact den_zero_of_lt (hp i hi)
  · simp [Polynomial.notMem_support_iff.mp hi, denExponent]

/-- Differentiation loses at most one power of the exceptional prime.
It loses none when the coefficient index is smaller than that prime. -/
private theorem derivative_jump {p n : ℕ} (hp : p.Prime) (hn : n+1 ≤ p)
    {g : ℚ⟦X⟧} (hjump : (if n+1 = p then 1 else 0) < denExponent p (coeff (n+1) g)) :
    0 < denExponent p (coeff n (derivative ℚ g)) := by
  have he : denExponent p ((↑(n+1 : ℕ) : ℚ)⁻¹) = if n+1 = p then 1 else 0 := by
    unfold denExponent
    rw [Rat.den_inv_of_ne_zero (by positivity), Rat.num_natCast, Int.natAbs_natCast]
    split
    · rename_i h
      rw [h, hp.factorization_self]
    · exact Nat.factorization_eq_zero_of_not_dvd fun h ↦ by
        have := Nat.le_of_dvd (Nat.succ_pos n) h
        omega
  have hc : coeff n (derivative ℚ g) * (↑(n+1 : ℕ) : ℚ)⁻¹ = coeff (n+1) g := by
    rw [coeff_derivative, ← Nat.cast_succ, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hm := den_mul p (coeff n (derivative ℚ g)) (↑(n+1 : ℕ) : ℚ)⁻¹
  rw [hc, he] at hm
  omega

/-- A jump of the differentiated series is the first jump of the
Wronskian at the same prime. -/
private theorem first_wronskian_jump {p n : ℕ} (f g : ℚ⟦X⟧)
    (hf0 : coeff 0 f = 1) (hf : ∀ i, denExponent p (coeff i f) = 0)
    (hg : ∀ i < n+1, denExponent p (coeff i g) = 0)
    (hj : 0 < denExponent p (coeff n (derivative ℚ g))) :
    let W := f * derivative ℚ g - derivative ℚ f * g
    (∀ i < n, denExponent p (coeff i W) = 0) ∧ 0 < denExponent p (coeff n W) := by
  intro W
  have hbefore (i : ℕ) (hi : i < n) : denExponent p (coeff i (derivative ℚ g)) = 0 :=
    integral_derivative (hg (i+1) (by omega))
  have hregular (i : ℕ) (hi : i ≤ n) : denExponent p (coeff i (derivative ℚ f * g)) = 0 :=
    integral_product (fun j _ ↦ integral_derivative (hf (j+1))) (fun j hj ↦ hg j (by omega))
  constructor
  · intro i hi
    unfold W
    rw [map_sub]
    exact integral_sub
      (integral_product (fun j _ ↦ hf j) (fun j hj ↦ hbefore j (by omega)))
      (hregular i hi.le)
  · have hmain : 0 < denExponent p (coeff n (f * derivative ℚ g)) := by
      simpa only [zero_add] using product_jump (d := 0) f (derivative ℚ g)
        hf (by intro i hi; omega) hbefore (by rw [hf0, one_mul]; exact hj)
    have hneg : denExponent p (-coeff n (derivative ℚ f * g)) = 0 := by
      simpa [denExponent] using hregular n le_rfl
    unfold W
    rw [map_sub, sub_eq_add_neg, add_comm,
      denExponent_add_eq p (lt_of_eq_of_lt hneg hmain)]
    exact hmain

/-- The obstruction to a rational first-order Wronskian identity.
This applies both at the prime index and at the smaller half-prime
index. It imposes no condition on the value of `Q` at the origin. -/
theorem seed_wronskian (f g : ℚ⟦X⟧) (hf0 : coeff 0 f = 1)
    (hf : ∀ n, ∃ z : ℤ, coeff n f = z)
    (hg : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ m : ℕ, 0 < m ∧ m ≤ p ∧
      (∀ i < m, denExponent p (coeff i g) = 0) ∧
      (if m = p then 1 else 0) < denExponent p (coeff m g))
    (P Q : Polynomial ℚ) (hQ : Q ≠ 0) :
    (Q : ℚ⟦X⟧) * (f * derivative ℚ g - derivative ℚ f * g) ≠ (P : ℚ⟦X⟧) * f := by
  classical
  intro he
  have hex : ∃ i, coeff i (Q : ℚ⟦X⟧) ≠ 0 := by
    by_contra! hz
    apply hQ
    ext i
    simpa only [Polynomial.coeff_coe, Polynomial.coeff_zero] using hz i
  let d := Nat.find hex
  let c := coeff d (Q : ℚ⟦X⟧)
  have hc : c ≠ 0 := Nat.find_spec hex
  have hd : ∀ i < d, coeff i (Q : ℚ⟦X⟧) = 0 :=
    fun _ hi ↦ not_not.mp (Nat.find_min hex hi)
  have hlarge : ∀ᶠ p : ℕ in atTop, ¬p.Prime := by
    filter_upwards [hg, poly_integral P, poly_integral Q, eventually_gt_atTop c.den,
      eventually_gt_atTop (c⁻¹).den] with p hj hP hR hcp hci hp
    obtain ⟨m, hm, hmp, hb, hjump⟩ := hj hp
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hf' (i : ℕ) : denExponent p (coeff i f) = 0 := by
      obtain ⟨z, hz⟩ := hf i
      simp [hz, denExponent]
    obtain ⟨hbefore, hbad⟩ :=
      first_wronskian_jump f g hf0 hf' hb (derivative_jump hp hmp hjump)
    have ht := product_jump (Q : ℚ⟦X⟧) _ hR hd hbefore
      (by rw [denExponent_smul_of_unit hc hcp hci]; exact hbad)
    rw [he, integral_product (fun i _ ↦ hP i) (fun i _ ↦ hf' i)] at ht
    exact (lt_irrefl _) ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlarge
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  exact hN p hpN hp

end BinomialPowerSums.LucasRelations
