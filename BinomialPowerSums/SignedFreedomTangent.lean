import BinomialPowerSums.HarmonicCoefficient
import BinomialPowerSums.SignedFreedomDigits
import BinomialPowerSums.OrdinarySecondDigitQuotient

/-!
# Two-digit expansion of the corrected signed quadratic coefficient

Write `F,H,K` for deformation coefficients of degrees zero, one and
two, in the full row variable. The expression `8FK+(r-3)H²` has no
constant or linear term. Its skew correction has the same vanishing,
which removes the apparent denominator at half a prime.
-/

namespace BinomialPowerSums.SignedFreedom.Digits

open PowerSeries Finset Companions Coincident Coincident.OrdinarySquare
  Coincident.DigitTangent AperyConstants
open scoped PowerSeries
noncomputable section
set_option maxHeartbeats 600000

variable {p r : ℕ}

def S (r d : ℕ) : ℚ⟦X⟧ := mk (fun n => coeff d (row (-1) r n reciprocalWeight))
def M (r d : ℕ) : ℚ⟦X⟧ := mk (fun n => coeff d (markedRow r n 1 reciprocalWeight))

def Z (r : ℕ) := C (8:ℚ) * (S r 0 * S r 2) + C ((r:ℚ)-3) * (S r 1 * S r 1)

def marker (r : ℕ) :=
  C (8:ℚ) * (M r 0 * S r 2 + S r 0 * M r 2) +
    C ((r:ℚ)-3) * (M r 1 * S r 1 + S r 1 * M r 1)

def evenLow (p r : ℕ) := low p (mk (evenH r))
def oddLow (p r : ℕ) := low p (mk (oddH r))
def plain (p r : ℕ) := low p (S r 0)

theorem coeff_S_zero (r n : ℕ) : coeff n (S r 0) = (LucasRelations.signedRow r n:ℚ) := by
  rw [S,coeff_mk,coeff_zero_eq_constantCoeff_apply,constantCoeff_row]
  rfl

private theorem bounded_of_clear (hp : p.Prime) (x : ℚ) {d : ℕ} {z : ℤ}
    (hz : (den p:ℚ)^d*x=z) : padicNorm p x ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hu : padicNorm p ((den p : ℚ)^d) = 1 := by
    simpa only [Nat.cast_pow] using (padicNorm.nat_eq_one_iff (den p^d)).mpr
      (fun h ↦ den_unit hp (hp.dvd_of_dvd_pow h))
  have hh := padicNorm.of_int (p:=p) z
  rwa [← hz,padicNorm.mul,hu,one_mul] at hh

theorem raw_bound (hp : p.Prime) (r d : ℕ) (n : ℕ) (hn : n < p) :
    padicNorm p (coeff n (S r d)) ≤ 1 := by
  obtain ⟨_,hu,_⟩ := lift_short (-1) r d hp hn
  rw [S,coeff_mk]
  exact bounded_of_clear hp _ hu

private theorem bounded_h (hp : p.Prime) (r : ℕ) :
    Bounded p (evenLow p r) ∧ Bounded p (oddLow p r) := by
  constructor
  · apply truncated hp
    intro n hn
    obtain ⟨_,hu,_⟩ := lift_correction hp hn r (fun _ => n) (fun _ _ => le_rfl)
    rw [coeff_mk]
    exact bounded_of_clear hp _ (d:=1) (by rw [pow_one]; exact hu)
  · apply truncated hp
    intro n hn
    obtain ⟨_,hu,_⟩ := lift_correction hp hn r id (fun _ h => h)
    rw [coeff_mk]
    exact bounded_of_clear hp _ (d:=1) (by rw [pow_one]; exact hu)

theorem signed_approx (hp : p.Prime) (ho : 2 < p) (hr : 2 ≤ r) (d : ℕ) :
    Approx p (C ((p:ℚ)^d) * S r d)
      (plain p r * expand p hp.ne_zero (S r d))
      (evenLow p r * expand p hp.ne_zero (euler (S r d)) +
        oddLow p r * expand p hp.ne_zero (M r d)) := by
  have hS := raw_bound hp r d
  have hm (n : ℕ) (hn : n < p) : padicNorm p (coeff n (M r d)) ≤ 1 := by
    obtain ⟨_,hu,_⟩ := lift_marked hp hn r d
    rw [M,coeff_mk]
    exact bounded_of_clear hp _ hu
  obtain ⟨he,hq⟩ := bounded_h hp r
  refine ⟨(truncated hp _ (raw_bound hp r 0)).mul hp (expanded hp _ hS),
    (he.mul hp (expanded_euler hp _ hS)).add hp (hq.mul hp (expanded hp _ hm)),?_⟩
  intro n hn
  have ha : n/p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [sq] using hn)
  have hb := Nat.mod_lt n hp.pos
  have hh := correction_digits d hp ho ha hb hr
  rw [Nat.div_add_mod] at hh
  simp only [map_sub,coeff_C_mul,map_add,plain,low,evenLow,oddLow,
    HarmonicDigits.coeff_trunc_expand,coeff_euler,coeff_S_zero]
  simp only [S,M,coeff_mk]
  apply lt_of_eq_of_lt _ hh
  congr 1
  ring

private theorem constant (hp : p.Prime) (r : ℕ) :
    Bounded p (C (8:ℚ)) ∧ Bounded p (C ((r:ℚ)-3)) := by
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · exact Bounded.constant _ (by simpa using padicNorm.of_nat (p:=p) 8)
  · exact Bounded.constant _ (by simpa using padicNorm.of_int (p:=p) ((r:ℤ)-3))

theorem corrected_approx (hp : p.Prime) (ho : 2 < p) (hr : 2 ≤ r) :
    Approx p (C ((p:ℚ)^2) * Z r)
      (plain p r ^ 2 * expand p hp.ne_zero (Z r))
      (plain p r * evenLow p r * expand p hp.ne_zero (euler (Z r)) +
        plain p r * oddLow p r * expand p hp.ne_zero (marker r)) := by
  have h := signed_approx hp ho hr
  obtain ⟨h₈,hc⟩ := constant hp r
  have h₁ := (Approx.exact h₈).mul hp ((h 0).mul hp (h 2))
  have h₂ := (Approx.exact hc).mul hp ((h 1).mul hp (h 1))
  have he (q : ℚ) : euler (C q) = 0 := by
    simp [euler]
  convert h₁.add hp h₂ using 1
  · simp only [Z,pow_zero,map_one,pow_one,map_pow]; ring
  · simp only [Z,map_mul,map_add,expand_C]; ring
  · have ea (f g : ℚ⟦X⟧) : euler (f+g) = euler f + euler g := by
      simp only [euler,map_add,mul_add]
    simp only [Z,marker,map_add,ea,euler_mul,he,map_mul,expand_C,map_zero]
    ring

/-- The common leading coefficient of the corrected row at high digit two. -/
def lead (r : ℕ) : ℚ :=
  2 * r * (2*(r:ℚ)^2 + 3*r + 5 - 4*2^r)


theorem S_at_zero (r d : ℕ) : coeff 0 (S r d) = if d = 0 then 1 else 0 := by
  rw [S,coeff_mk]
  simp [row,side,coeff_one]

theorem M_at_zero (r d : ℕ) : coeff 0 (M r d) = if d = 1 then 1 else 0 := by
  rw [M,coeff_mk]
  simp [markedRow,side,coeff_X]

theorem S_at_one (r d : ℕ) : coeff 1 (S r d) =
    coeff d (geometric (-1:ℚ)^r - geometric (1:ℚ)^r) := by
  rw [S,coeff_mk]
  simp [row,side,reciprocalWeight,sub_eq_add_neg,sum_range_succ]

theorem M_at_one (r d : ℕ) : coeff 1 (M r d) =
    coeff d ((geometric (-1:ℚ)^r - geometric (1:ℚ)^r)*X + geometric (1:ℚ)^r) := by
  rw [M,coeff_mk]
  congr 1
  simp [markedRow,side,reciprocalWeight,sum_range_succ]
  ring


private theorem S_zero (r d : ℕ) : constantCoeff (S r d) = if d=0 then 1 else 0 := by
  rw [←coeff_zero_eq_constantCoeff_apply,S_at_zero]

private theorem M_zero (r d : ℕ) : constantCoeff (M r d) = if d=1 then 1 else 0 := by
  rw [←coeff_zero_eq_constantCoeff_apply,M_at_zero]

private theorem S_one (r : ℕ) : coeff 1 (S r 1) = -2*r := by
  rw [S_at_one,map_sub,coeff_one_pow,coeff_one_pow]
  simp
  ring

private theorem S_two (r : ℕ) : coeff 1 (S r 2) = 0 := by
  cases r with
  | zero => simp [S_at_one]
  | succ r => norm_num [S_at_one,coeff_geometric_pow]

private theorem M_two (r : ℕ) : coeff 1 (M r 2) = (r:ℚ)*(r-3)/2 := by
  rw [M_at_one,map_add,show 2=1+1 by rfl,coeff_succ_mul_X,←S_at_one,S_one]
  cases r with
  | zero => norm_num [coeff_one]
  | succ r =>
    rw [coeff_geometric_pow,show r+(1+1)=r+2 by rfl,
      ← Nat.choose_symm (by omega : r ≤ r+2),Nat.add_sub_cancel_left,Nat.cast_choose_two]
    push_cast
    ring

theorem coeff_Z_zero (r : ℕ) : coeff 0 (Z r) = 0 := by
  simp [coeff_zero_eq_constantCoeff_apply,Z,S_zero]

theorem coeff_Z_one (r : ℕ) : coeff 1 (Z r) = 0 := by
  norm_num [Z,coeff_C_mul,coeff_one_mul,S_zero,S_two]

theorem coeff_marker_zero (r : ℕ) : coeff 0 (marker r) = 0 := by
  simp [coeff_zero_eq_constantCoeff_apply,marker,M_zero,S_zero]

theorem coeff_marker_one (r : ℕ) : coeff 1 (marker r) = 0 := by
  norm_num [marker,coeff_C_mul,coeff_one_mul,S_zero,M_zero,S_one,S_two,M_two]
  ring

private theorem coeff_two (f g : ℚ⟦X⟧) :
    coeff 2 (f*g) = coeff 0 f * coeff 2 g + coeff 1 f * coeff 1 g + coeff 2 f * coeff 0 g := by
  rw [coeff_mul,show antidiagonal 2 = {(0,2),(1,1),(2,0)} by decide]
  simp only [sum_insert (by decide : (0,2) ∉ ({(1,1),(2,0)}:Finset (ℕ×ℕ))),
    sum_insert (by decide : (1,1) ∉ ({(2,0)}:Finset (ℕ×ℕ))),sum_singleton,add_assoc]

private theorem S_at_two (r : ℕ) :
    coeff 2 (S r 2) = (r:ℚ) * ((5+9*r)/4 - 2^r) := by
  let x (k : ℕ) := (side reciprocalWeight k * side (fun i => -reciprocalWeight i) (2-k))^r
  have h (k : ℕ) := coeff_two_deformed_factors r k (2-k)
  change ∀ k : ℕ, 2 * coeff 2 (x k) = _ at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num [harmonicSquare,_root_.harmonic,reciprocalWeight,sum_range_succ] at h0 h1 h2
  have he (k : ℕ) : ((((-1:ℤ)^k * ((2:ℕ).choose k:ℤ)^r:ℤ) : ℚ⟦X⟧)) =
      C ((-1:ℚ)^k * ((2:ℕ).choose k:ℚ)^r) := by simp
  rw [S,coeff_mk,row,map_sum]
  simp only [he,coeff_C_mul]
  change ∑ k ∈ range (2+1), (-1:ℚ)^k * ((2:ℕ).choose k:ℚ)^r * coeff 2 (x k) = _
  norm_num [sum_range_succ,Nat.choose]
  linear_combination h0/2 - (2:ℚ)^r*h1/2 + h2/2

theorem coeff_Z_two (r : ℕ) : coeff 2 (Z r) = lead r := by
  have h₁ : coeff 1 (S r 1) = -2 * r := by
    rw [S_at_one,map_sub,coeff_one_pow,coeff_one_pow]
    simp
    ring
  have h₀ : coeff 1 (S r 0) = 0 := by
    rw [S_at_one,map_sub,coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply]
    simp
  rw [Z,map_add,coeff_C_mul,coeff_C_mul,coeff_two,coeff_two,h₀,h₁,S_at_two]
  norm_num [S_at_zero,lead]
  ring

theorem lead_ne (hr : 4 ≤ r) : lead r ≠ 0 := by
  have h (n : ℕ) (hn : 4 ≤ n) :
      2*(n:ℚ)^2+3*n+5 < 4*2^n := by
    induction n,hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hn' : (4:ℚ) ≤ n := by exact_mod_cast hn
      rw [pow_succ (2:ℚ) n]
      push_cast
      nlinarith
  unfold lead
  exact mul_ne_zero (by positivity) (sub_neg.mpr (h _ hr)).ne

end
end BinomialPowerSums.SignedFreedom.Digits
