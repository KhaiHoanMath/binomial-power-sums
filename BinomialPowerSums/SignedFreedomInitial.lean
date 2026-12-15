import BinomialPowerSums.SignedFreedomTangent
import BinomialPowerSums.OrdinarySecondDigitSeparation

/-!
# The first exception in the corrected signed row

At every position below twice the prime, the corrected full series is
integral. At twice the prime its scaled value is fixed modulo the square.
The next even position records the harmonic correction of the exponent.
-/

namespace BinomialPowerSums.SignedFreedom.Digits

open PowerSeries Finset Companions Coincident Coincident.OrdinarySquare
  Coincident.DigitTangent AperyConstants SignedHarmonicDigits
open scoped PowerSeries
noncomputable section

variable {p r s : ℕ}

def full (s : ℕ) := inverse s ^ 2 * Z (s+1)

def weight (s : ℕ) := evenH (s+1) 2

theorem full_approx (hp : p.Prime) (ho : 2 < p) (hs : 1 ≤ s) :
    Approx p (C ((p:ℚ)^2) * full s)
      (inverse s ^ 2 * plain p (s+1) ^ 2 * expand p hp.ne_zero (Z (s+1)))
      (inverse s ^ 2 * (plain p (s+1) * evenLow p (s+1)) * expand p hp.ne_zero (euler (Z (s+1))) +
        inverse s ^ 2 * (plain p (s+1) * oddLow p (s+1)) * expand p hp.ne_zero (marker (s+1))) := by
  have hi : Bounded p (inverse s) := fun n _ => inverse_integral _ _ _ hp
  have hi2 : Bounded p (inverse s ^ 2) := by rw [pow_two]; exact hi.mul hp hi
  have hh := (Approx.exact hi2).mul hp (corrected_approx hp ho (by omega : 2 ≤ s+1))
  simpa only [full,mul_assoc,mul_add,zero_mul,zero_add,mul_left_comm] using hh

theorem Z_low (r : ℕ) : ∀ n < 2, coeff n (Z r) = 0 := by
  intro n hn
  interval_cases n
  · exact coeff_Z_zero _
  · exact coeff_Z_one _

theorem mark_low (r : ℕ) : ∀ n < 2, coeff n (marker r) = 0 := by
  intro n hn
  interval_cases n
  · exact coeff_marker_zero _
  · exact coeff_marker_one _

theorem euler_low (r : ℕ) : ∀ n < 2, coeff n (euler (Z r)) = 0 := by
  intro n hn
  rw [coeff_euler,Z_low _ _ hn,mul_zero]

private theorem early {n : ℕ} (hp : p.Prime) (hn : n < 2*p)
    (f g : ℚ⟦X⟧) (hg : ∀ k < 2, coeff k g = 0) :
    coeff n (f * expand p hp.ne_zero g) = 0 := by
  have hi : n/p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr hn
  have he := first_block (a := n/p) hp (Nat.mod_lt n hp.pos) f g
    (fun k hk => hg k (hk.trans hi))
  rwa [Nat.div_add_mod,hg _ hi,mul_zero] at he

theorem integral_before (hp : p.Prime) (ho : 2 < p) (hs : 1 ≤ s) {n : ℕ} (hn : n < 2*p) :
    padicNorm p (coeff n (full s)) ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h := (full_approx hp ho hs).error n (by nlinarith)
  rw [map_sub,coeff_C_mul,map_sub,coeff_C_mul,map_add,early hp hn _ _ (Z_low _),
    early hp hn _ _ (euler_low _),early hp hn _ _ (mark_low _),add_zero,sub_zero,sub_zero] at h
  have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [←mul_assoc, sq,inv_mul_cancel_left₀ hpq] at h
  have hz := HarmonicDigits.den_zero_of_scaled_small hp _ h
  rw [←Rat.num_div_den (coeff n (full s)),padicNorm.div,
    (padicNorm.nat_eq_one_iff _).mpr (fun hd =>
      (hp.factorization_pos_of_dvd (Rat.den_nz _) hd).ne' hz),div_one]
  exact padicNorm.of_int _

private theorem low_product (p : ℕ) (f g : ℚ⟦X⟧) {b : ℕ} (hb : b < p) :
    coeff b (f * low p g) = coeff b (f*g) := by
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro z hz
  have := mem_antidiagonal.mp hz
  rw [low,Polynomial.coeff_coe,coeff_trunc,if_pos (by omega : z.2 < p)]

theorem compact_product (p s : ℕ) (g : ℚ⟦X⟧) {b : ℕ} (hb : b < p) :
    coeff b (inverse s ^ 2 * (low p (S (s+1) 0) * low p g)) = coeff b (inverse s * g) := by
  have hs : S (s+1) 0 = seed s := by ext n; rw [coeff_S_zero,coeff_seed]
  rw [←mul_assoc,low_product p _ g hb,mul_right_comm,low_product p _ _ hb,hs,
    pow_two,mul_right_comm,mul_assoc (inverse s),inverse_seed,mul_one]

theorem leading (hp : p.Prime) (ho : 2 < p) (hs : 1 ≤ s) {b : ℕ} (hb : b < p) :
    padicNorm p ((p:ℚ)^2 * coeff (p*2+b) (full s) -
      (if b=0 then lead (s+1) else 0)) < 1 := by
  have hn : p*2+b < p^2 := by nlinarith
  have hh := (full_approx hp ho hs).first hp _ hn
  have hs0 : S (s+1) 0 = seed s := by ext n; rw [coeff_S_zero,coeff_seed]
  rw [map_sub,coeff_C_mul,first_block hp hb _ _ (Z_low _),coeff_Z_two,
    pow_two (plain p _),plain,compact_product p s _ hb,hs0,inverse_seed,coeff_one] at hh
  split_ifs at hh ⊢ <;> simpa only [one_mul,zero_mul] using hh

private theorem odd_initial (s : ℕ) :
    coeff 0 (inverse s * mk (oddH (s+1))) = 0 ∧
    coeff 2 (inverse s * mk (oddH (s+1))) = 0 := by
  have h₀ : oddH (s+1) 0 = 0 := by simp [oddH,harmonic]
  have h₂ : oddH (s+1) 2 = 0 := by
    norm_num [oddH,harmonic,reciprocalWeight,sum_range_succ,Nat.choose]
  have h₁ := congrArg (coeff 1) (inverse_seed s)
  have hs₁ : coeff 1 (seed s) = 0 := by simp [LucasRelations.signedRow,sum_range_succ]
  have hs₀ : constantCoeff (seed s) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_seed]
    simp [LucasRelations.signedRow]
  rw [coeff_one_mul,hs₀,hs₁,coeff_one] at h₁
  norm_num at h₁
  constructor
  · rw [coeff_zero_eq_constantCoeff_apply,map_mul,←coeff_zero_eq_constantCoeff_apply (mk _),
      coeff_mk,h₀,mul_zero]
  · rw [coeff_mul,show antidiagonal 2 = {(0,2),(1,1),(2,0)} by decide]
    simp only [sum_insert (by decide : (0,2) ∉ ({(1,1),(2,0)}:Finset (ℕ×ℕ))),
      sum_insert (by decide : (1,1) ∉ ({(2,0)}:Finset (ℕ×ℕ))),sum_singleton,
      coeff_mk,h₀,h₁,h₂,mul_zero,zero_mul,add_zero]

private theorem even_initial (s : ℕ) :
    coeff 0 (inverse s * mk (evenH (s+1))) = 0 ∧
    coeff 2 (inverse s * mk (evenH (s+1))) = weight s := by
  have h₀ : evenH (s+1) 0 = 0 := by simp [evenH,harmonic]
  have h₁ := congrArg (coeff 1) (inverse_seed s)
  have hs₁ : coeff 1 (seed s) = 0 := by simp [LucasRelations.signedRow,sum_range_succ]
  have hs₀ : constantCoeff (seed s) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_seed]
    simp [LucasRelations.signedRow]
  rw [coeff_one_mul,hs₀,hs₁,coeff_one] at h₁
  norm_num at h₁
  have hi := congrArg constantCoeff (inverse_seed s)
  rw [map_mul,hs₀,mul_one,map_one,←coeff_zero_eq_constantCoeff_apply] at hi
  constructor
  · rw [coeff_zero_eq_constantCoeff_apply,map_mul,←coeff_zero_eq_constantCoeff_apply (mk _),
      coeff_mk,h₀,mul_zero]
  · rw [coeff_mul,show antidiagonal 2 = {(0,2),(1,1),(2,0)} by decide]
    simp only [sum_insert (by decide : (0,2) ∉ ({(1,1),(2,0)}:Finset (ℕ×ℕ))),
      sum_insert (by decide : (1,1) ∉ ({(2,0)}:Finset (ℕ×ℕ))),sum_singleton,
      coeff_mk,h₀,h₁,hi,mul_zero,zero_mul,add_zero,one_mul,weight]

theorem refined (hp : p.Prime) (ho : 2 < p) (hs : 1 ≤ s) {b : ℕ} (hb : b=0 ∨ b=2) :
    padicNorm p ((((p:ℚ)^2 * coeff (p*2+b) (full s) -
      (if b=0 then lead (s+1) else 0)) / p) -
      (if b=0 then 0 else weight s * (2*lead (s+1)))) < 1 := by
  have hb' : b < p := by omega
  have hn : p*2+b < p^2 := by nlinarith
  have hh := (full_approx hp ho hs).error _ hn
  have hs0 : S (s+1) 0 = seed s := by ext n; rw [coeff_S_zero,coeff_seed]
  rw [map_sub,coeff_C_mul,map_sub,coeff_C_mul,map_add,first_block hp hb' _ _ (Z_low _),
    first_block hp hb' _ _ (euler_low _),first_block hp hb' _ _ (mark_low _),
    coeff_euler,coeff_Z_two,pow_two (plain p _),plain,evenLow,oddLow,
    compact_product p s _ hb',compact_product p s _ hb',compact_product p s _ hb',
    hs0,inverse_seed,coeff_one] at hh
  rcases hb with rfl | rfl
  · simpa only [if_true,one_mul,(odd_initial s).1,(even_initial s).1,zero_mul,add_zero,
      div_eq_mul_inv,mul_comm] using hh
  · simpa only [if_neg (by decide : (2:ℕ) ≠ 0), (odd_initial s).2,(even_initial s).2,
      zero_mul,add_zero,Nat.cast_ofNat,div_eq_mul_inv,mul_comm] using hh

theorem weight_formula (s : ℕ) : weight s = ((s:ℚ)+1) * (3-2^(s+1))/2 := by
  norm_num [weight,evenH,harmonic,reciprocalWeight,sum_range_succ,Nat.choose]
  ring

theorem weight_ne {s t : ℕ} (hs : 3 ≤ s) (hst : s < t) : weight s ≠ weight t := by
  rw [weight_formula,weight_formula]
  have hpow : (3:ℚ) < 2^(s+1) :=
    lt_of_lt_of_le (by norm_num : (3:ℚ) < 2^2) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hlt : (2:ℚ)^(s+1) < 2^(t+1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hs' : (s:ℚ) < t := by exact_mod_cast hst
  apply ne_of_gt
  nlinarith

end
end BinomialPowerSums.SignedFreedom.Digits
