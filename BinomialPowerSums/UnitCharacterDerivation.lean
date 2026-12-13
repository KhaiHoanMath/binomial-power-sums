import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! # Differentiating integer characters of coordinate units -/

namespace BinomialPowerSums.UnitCharacterDerivation
noncomputable section
variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

theorem nat_eigen (D : Derivation K A A) (u a : A) (h : D u=a*u) (n : ℕ) :
    D (u^n)=(n:A)*a*u^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,D.leibniz,ih,h]
    simp only [smul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring

theorem inverse_eigen (D : Derivation K A A) (u : Aˣ) (a : A) (h : D (u:A)=a*u) :
    D ((u⁻¹:Aˣ):A)=(-a)*((u⁻¹:Aˣ):A) := by
  calc
    _ = -(((u⁻¹:Aˣ):A)^2) * (a*(u:A)) := by
      simpa only [h,smul_eq_mul] using D.leibniz_of_mul_eq_one u.inv_mul
    _ = (-a)*((u⁻¹:Aˣ):A) * (((u⁻¹:Aˣ):A)*(u:A)) := by ring
    _ = (-a)*((u⁻¹:Aˣ):A) := by rw [u.inv_mul,mul_one]

/-- An integer character has its expected integral logarithmic weight in
an arbitrary commutative ring, with no field-of-fractions replacement. -/
theorem integer_eigen (D : Derivation K A A) (u : Aˣ) (a : A)
    (h : D (u:A)=a*u) (n : ℤ) :
    D ((u^n:Aˣ):A)=(n:A)*a*((u^n:Aˣ):A) := by
  cases n with
  | ofNat n => simpa using nat_eigen D (u:A) a h n
  | negSucc n =>
    have hh := nat_eigen D ((u⁻¹:Aˣ):A) (-a) (inverse_eigen D u a h) (n+1)
    rw [zpow_negSucc,← inv_pow,Units.val_pow_eq_pow_val,hh]
    simp only [Int.cast_negSucc,Nat.cast_add,Nat.cast_one]
    ring

theorem product_eigen {ι : Type*} (D : Derivation K A A) (s : Finset ι)
    (u a : ι → A) (h : ∀ i∈s, D (u i)=a i*u i) :
    D (∏ i∈s,u i)=(∑ i∈s,a i)*(∏ i∈s,u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,D.leibniz,
      h i (Finset.mem_insert_self i s),ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]
    simp only [smul_eq_mul]
    ring

end
end BinomialPowerSums.UnitCharacterDerivation
