import BinomialPowerSums.HalfPrime

/-! # The second term in the half-prime expansion

Pair the endpoints in the cleared row of length `p+1`. Their two
geometric factors agree to second order apart from a linear
difference, and the sum of the linear terms is `p`. The difference
of their powers thus supplies a common correction factor
`(2 + (r-1)*p)` in the doubled row.
-/

namespace BinomialPowerSums.Companions
open PowerSeries Finset
noncomputable section

namespace HalfSlope

private theorem twice_pow {R : Type*} [CommRing R] (x : R)
    (hx : (x - 1)^3 = 0) (r : ℕ) :
    2*x^r = 2 + 2*(r:R)*(x-1) + r*((r:R)-1)*(x-1)^2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.cast_succ]
    linear_combination x * ih + (r:R)*((r:R)-1) * hx

private theorem cubic_diff {R : Type*} [CommRing R] (q z : R)
    (hq : q^3 = 0) (r : ℕ) :
    2*((1+q*z+q^2*(z^2-z))^r - (1+q*(1-z)+q^2*(z^2-z))^r) =
      -(r:R) * (2+((r:R)-1)*q)*q*(1-2*z) := by
  let a := 1+q*z+q^2*(z^2-z)
  let b := 1+q*(1-z)+q^2*(z^2-z)
  have h₁ : a-b = q*(2*z-1) := by unfold a b; ring
  have h₂ : q*(a+b-2-q) = 0 := by
    unfold a b
    linear_combination 2*(z^2-z)*hq
  have ha : (a-1)^3 = 0 := by
    rw [show a-1=q*(z+q*(z^2-z)) by unfold a; ring, mul_pow, hq, zero_mul]
  have hb : (b-1)^3 = 0 := by
    rw [show b-1=q*(1-z+q*(z^2-z)) by unfold b; ring, mul_pow, hq, zero_mul]
  change 2*(a^r-b^r) = _
  linear_combination twice_pow a ha r - twice_pow b hb r +
    (2*(r:R) + r*((r:R)-1)*(a+b-2))*h₁ + (r:R)*((r:R)-1)*(2*z-1)*h₂

private theorem geometric_cubic {R : Type*} [CommRing R] (u : R) (hu : u^3 = 0) :
    geometric u = 1 + C u * X + (C u * X)^2 := by
  have hx : (C u * X)^3 = 0 := by rw [mul_pow, ← map_pow, hu, map_zero, zero_mul]
  have hg := geometric_mul_one_sub u
  linear_combination (1 + C u * X + (C u * X)^2) * hg + geometric u * hx

theorem endpoint {R : Type*} [CommRing R] (q D : R) (hq : q^3 = 0) (r : ℕ) :
    2 * (geometric ((q-q^2)*D)^r - (C q+1)^r * geometric (-(q*D))^r) =
      -(r : PowerSeries R) * (2+((r:PowerSeries R)-1)*C q)*C q*(1-2*C D*X) := by
  have hq' : (C q)^3 = 0 := by rw [← map_pow, hq, map_zero]
  have hu : ((q-q^2)*D)^3 = 0 := by
    rw [show (q-q^2)*D=q*((1-q)*D) by ring, mul_pow, hq, zero_mul]
  have hv : (-(q*D))^3 = 0 := by rw [show -(q*D)=q*(-D) by ring, mul_pow, hq, zero_mul]
  let z := C D * X
  have ha : geometric ((q-q^2)*D) = 1+C q*z+(C q)^2*(z^2-z) := by
    rw [geometric_cubic _ hu, map_mul, map_sub, map_pow]
    unfold z
    linear_combination (C q - 2)*(C D*X)^2*hq'
  have hb : (C q+1)*geometric (-(q*D)) = 1+C q*(1-z)+(C q)^2*(z^2-z) := by
    rw [geometric_cubic _ hv, map_neg, map_mul]
    unfold z
    linear_combination (C D*X)^2*hq'
  rw [← mul_pow, ha, hb]
  simpa only [z,mul_assoc] using cubic_diff (C q) z hq' r

private theorem endpoint_row_four {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : 3 ≤ r)
    (w : ℕ → ZMod (p^3)) :
    row (-1) r (p+1) w =
      side (fun i => -w i) p ^ r *
        (geometric (-w p)^r - ((p+1 : ℕ) : PowerSeries (ZMod (p^3)))^r * geometric (w 0)^r) +
      side w p ^ r *
        (geometric (w p)^r - ((p+1 : ℕ) : PowerSeries (ZMod (p^3)))^r * geometric (-w 0)^r) := by
  let R := PowerSeries (ZMod (p^3))
  let f (k : ℕ) : R := (-1)^k * ((p+1).choose k : R)^r *
    (side w k * side (fun i => -w i) (p+1-k))^r
  have hp3 : 2 < p := by have := hp.two_le; omega
  have hcut : ∑ k ∈ range (p+2), f k = ∑ k ∈ ({0,1,p,p+1} : Finset ℕ), f k := by
    symm
    apply sum_subset
    · intro k hk
      simp only [mem_insert, mem_singleton] at hk
      exact mem_range.mpr (by omega)
    · intro k hk hne
      simp only [mem_insert, mem_singleton, not_or] at hne
      have hlt := mem_range.mp hk
      have hc : p ∣ (p+1).choose k := hp.dvd_choose (by omega) (by omega) (by omega)
      have hc' : p^3 ∣ ((p+1).choose k)^r := (pow_dvd_pow p hr).trans (pow_dvd_pow_of_dvd hc r)
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hc'
      have hz' : (((p+1).choose k : ℕ) : R)^r = 0 := by
        simpa [R] using congrArg (C (R := ZMod (p^3))) hz
      simp [f, hz']
  have hside (v : ℕ → ZMod (p^3)) : side v (p+1) = side v p * geometric (v p) := by
    simp [side, prod_range_succ]
  have hside0 (v : ℕ → ZMod (p^3)) : side v 0 = 1 := by simp [side]
  have hside1 (v : ℕ → ZMod (p^3)) : side v 1 = geometric (v 0) := by simp [side]
  have hinit : row (-1) r (p+1) w = ∑ k ∈ range (p+2), f k := by simp [row, f, R]
  rw [hinit]
  rw [hcut]
  simp [f, R, show 1 ≠ p by omega, show p ≠ 0 by omega, show 0 ≠ p by omega,
    hside0, hside1, hside, (hp.odd_of_ne_two hp2).neg_one_pow, pow_succ (-1 : R) p, mul_pow]
  ring

variable {p : ℕ}

abbrev R (p : ℕ) := ZMod (p^3)
abbrev P (p : ℕ) := PowerSeries (R p)

private theorem last_value (hp : p.Prime) :
    let M := Nat.lcmUpto (p+1)
    let D : R p := (M/p : ℕ)
    ((M/(p+1) : ℕ) : R p) = ((p:R p)-(p:R p)^2) * D := by
  let M := Nat.lcmUpto (p+1)
  let D : R p := (M/p : ℕ)
  let u : R p := (M/(p+1) : ℕ)
  have hd : p+1 ∣ M := succ_dvd_rowLCM (N := p+1) (i := p) (by omega)
  have hpM : p ∣ M := dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos, by omega⟩ : p ∈ Icc 1 (p+1))
  have hv : ((p:R p)+1)*u = p*D := by
    unfold u D
    rw [← Nat.cast_succ, ← Nat.cast_mul, Nat.mul_div_cancel' hd, ← Nat.cast_mul,
      Nat.mul_div_cancel' hpM]
  have hq : (p:R p)^3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  change u = ((p:R p)-(p:R p)^2)*D
  linear_combination (1 - (p:R p) + (p:R p)^2)*hv + (D-u)*hq

theorem row_pair (hp : p.Prime) (hp2 : p ≠ 2) {r : ℕ} (hr : 3 ≤ r) :
    let M := Nat.lcmUpto (p+1)
    let D : R p := (M/p : ℕ)
    let w (i : ℕ) : R p := (M/(i+1) : ℕ)
    2 * row (-1) r (p+1) w = -(r:P p) * (2 + ((r:P p)-1)*(p:P p)) *
      ((p:P p) * side (fun i ↦ -w i) p ^ r * (1 + 2*C D*X) +
       (p:P p) * side w p ^ r * (1 - 2*C D*X)) := by
  let M := Nat.lcmUpto (p+1)
  let D : R p := (M/p : ℕ)
  let w (i : ℕ) : R p := (M/(i+1) : ℕ)
  have hpM : p ∣ M := dvd_lcm (f := id)
    (mem_Icc.mpr ⟨hp.pos, by omega⟩ : p ∈ Icc 1 (p+1))
  have h₀ : w 0 = p * D := by
    simp only [w, D, zero_add, Nat.div_one, ← Nat.cast_mul, Nat.mul_div_cancel' hpM]
  have h₁ : w p = ((p:R p)-(p:R p)^2) * D := last_value hp
  have hq : (p:R p)^3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  have hpos := endpoint (p:R p) D hq r
  have hneg := endpoint (p:R p) (-D) hq r
  simp only [map_natCast,map_neg,mul_neg,neg_neg] at hpos hneg
  dsimp only
  rw [endpoint_row_four hp hp2 hr w, h₁, h₀, Nat.cast_succ]
  linear_combination (side (fun i ↦ -w i) p ^ r)*hneg + (side w p ^ r)*hpos

end HalfSlope
end
end BinomialPowerSums.Companions
