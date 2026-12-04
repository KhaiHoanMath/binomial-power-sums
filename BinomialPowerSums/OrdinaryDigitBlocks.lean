import BinomialPowerSums.DigitFactors
import BinomialPowerSums.Lucas
import Mathlib.Data.Nat.Choose.Factorization

/-! # Exact digit factors and discarded columns in binomial power sums -/

namespace BinomialPowerSums.OrdinaryDigitExpansion

open Finset Companions

/-- Normalized ascending product, evaluated at the actual prime. -/
def digitProduct (a : ℚ) (b p : ℕ) : ℚ :=
  ∏ h ∈ range b, (1+a*(p : ℚ)*reciprocalWeight h)

/-- Value of the normalized good-column rational function. -/
def digitValue (a j : ℚ) (r b t p : ℕ) : ℚ :=
  (digitProduct a b p * (digitProduct j t p)⁻¹ * (digitProduct (a-j) (b-t) p)⁻¹)^r

private theorem digitProduct_choose (a b p : ℕ) :
    digitProduct a b p = ((p*a+b).choose b : ℚ) := by
  induction b with
  | zero => simp [digitProduct]
  | succ b ih =>
    rw [show digitProduct a (b+1) p = digitProduct a b p*(1+(a:ℚ)*p*reciprocalWeight b) by
      simp [digitProduct,prod_range_succ],ih]
    have h := congrArg (fun n : ℕ => (n : ℚ)) (Nat.add_one_mul_choose_eq (p*a+b) b)
    push_cast at h
    have hb : (b : ℚ)+1 ≠ 0 := by positivity
    dsimp [reciprocalWeight]
    push_cast
    field_simp
    linear_combination h

private theorem choose_as_ratio (n k : ℕ) (hk : k≤n) :
    (n.choose k : ℚ) = (n.factorial : ℚ) / ((k.factorial : ℚ)*((n-k).factorial : ℚ)) := by
  apply (eq_div_iff (by positivity)).mpr
  exact_mod_cast (show n.choose k*(k.factorial*(n-k).factorial)=n.factorial by
    rw [← mul_assoc,Nat.choose_mul_factorial_mul_factorial hk])

/-- Splitting a binomial coefficient into its large-block and small-digit factors. -/
theorem choose_digit_factorization (p a j b t : ℕ) (hj : j≤a) (ht : t≤b) :
    ((p*a+b).choose (p*j+t) : ℚ) = ((p*a).choose (p*j) : ℚ)*(b.choose t : ℚ)*
      (digitProduct a b p*(digitProduct j t p)⁻¹*(digitProduct ((a:ℚ)-j) (b-t) p)⁻¹) := by
  rw [← Nat.cast_sub hj,digitProduct_choose,digitProduct_choose,digitProduct_choose]
  have hJ := Nat.mul_le_mul_left p hj
  have hd : p*a-p*j=p*(a-j) := (Nat.mul_sub ..).symm
  have h1 : p*a+b-(p*j+t)=p*(a-j)+(b-t) := by omega
  rw [choose_as_ratio _ _ (by omega : p*j+t≤p*a+b),choose_as_ratio _ _ hJ,choose_as_ratio b t ht,
    choose_as_ratio _ b (by omega),choose_as_ratio _ t (by omega),choose_as_ratio _ (b-t) (by omega)]
  simp only [h1,Nat.add_sub_cancel,hd]
  field_simp

/-- Lucas's zero columns drop out completely at the full modulus `p^r`. -/
theorem ordinary_mod_good_columns {p r : ℕ} (hp : p.Prime) (hr : 0<r) (a b : ℕ) (hb : b<p) :
    (ordinary r (p*a+b) : ZMod (p^r)) = ∑ j ∈ range (a+1), ∑ t ∈ range (b+1),
      ((p*a+b).choose (p*j+t) : ZMod (p^r))^r := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← sum_choose_extended r (p*a+b) (p*(a+1)) hr (by rw [Nat.mul_succ]; omega),sum_blocks]
  apply sum_congr rfl
  intro j _
  symm
  apply sum_subset (range_mono (by omega))
  intro t ht hbt
  have ht' := mem_range.mp ht
  have hbt' : b < t := by simpa using hbt
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p*a+b) (k:=p*j+t)
  rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt ht',Nat.choose_eq_zero_of_lt hbt',zero_mul] at h
  have hd := pow_dvd_pow_of_dvd (Nat.modEq_zero_iff_dvd.mp h) r
  simpa using (ZMod.natCast_eq_zero_iff _ _).2 hd

end BinomialPowerSums.OrdinaryDigitExpansion
