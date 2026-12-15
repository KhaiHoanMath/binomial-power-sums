import BinomialPowerSums.GeometricDegreeIntegral
import BinomialPowerSums.GeometricDegreeCartan
import Mathlib.FieldTheory.Finite.Basic

/-! # Reduction of the Euler operator on a rational basis

Use the lattice of vectors with p-integral Laurent coefficients in a
fixed basis. The Euler operator preserves it for all large primes.
On the scalars its pth iterate is congruent to itself by Fermat's
theorem applied to the Laurent exponents.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open Filter
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter baseAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ

local notation "z" => (RatFunc.X : QK)
local instance geometricDegreeDifferential : Differential L := ⟨laurentD⟩

variable {V : Type} [AddCommGroup V] [Module QK V]
  {ι : Type} [Fintype ι] {p : ℕ} {P : ℕ → ℕ}

def scalarEuler : QK →+ QK where
  toFun a := z * a′
  map_zero' := by simp
  map_add' a b := by rw [map_add,mul_add]

def euler (D : Connection QK V) : V →+ V where
  toFun v := shift D 0 v
  map_zero' := by simp [shift]
  map_add' x y := by simp [shift,smul_add]

theorem euler_action (D : Connection QK V) (a : QK) (v : V) :
    euler D (a • v) = scalarEuler a • v + a • euler D v := by
  simp only [euler,shift,Rat.cast_zero,zero_smul,sub_zero,AddMonoidHom.coe_mk,
    ZeroHom.coe_mk,D.leibniz,smul_add,smul_smul,scalarEuler]
  rw [mul_comm z a]

theorem scalarEuler_coeff (a : QK) (m : ℤ) :
    (baseMap (scalarEuler a)).coeff m = m * (baseMap a).coeff m := by
  have h : baseMap z = x := by
    rw [← RatFunc.algebraMap_X,baseMap_polynomial,Polynomial.map_X,Polynomial.coe_X]
    rfl
  change (baseMap (z * rationalParameter.deriv a)).coeff m = _
  rw [map_mul,h,← baseMap_derivative]
  exact euler_coeff _ _

theorem scalarEuler_iterate (a : QK) (n : ℕ) (m : ℤ) :
    (baseMap (scalarEuler^[n] a)).coeff m = (m : ℂ)^n * (baseMap a).coeff m := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',scalarEuler_coeff,ih,pow_succ',mul_assoc]

variable [Fact p.Prime] {a : QK}

theorem Integral.integer (m : ℤ) : Integral p m := ⟨m,by simp,padicNorm.of_int m⟩

theorem Good.euler (ha : Good p (baseMap a)) (n : ℕ) :
    Good p (baseMap (scalarEuler^[n] a)) := by
  intro m
  rw [scalarEuler_iterate,← Int.cast_pow]
  exact (Integral.integer _).mul (ha _)

theorem Good.fermat (ha : Good p (baseMap a)) :
    ∃ c : QK, Good p (baseMap c) ∧ scalarEuler^[p] a - scalarEuler a = p • c := by
  have hp : (p : QK) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨(scalarEuler^[p] a - scalarEuler a) / p,?_,?_⟩
  · intro m
    have hd : (p : ℤ) ∣ m^p - m := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,ZMod.pow_card,sub_self]
    obtain ⟨k,hk⟩ := hd
    have he : (m : ℂ)^p - (m : ℂ) = p * (k : ℂ) := by exact_mod_cast hk
    have hz : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hcoeff (b : QK) :
        (baseMap (b / p)).coeff m = (p : ℂ)⁻¹ * (baseMap b).coeff m := by
      have h : ((p : L))⁻¹ = algebraMap ℂ L (p : ℂ)⁻¹ := by rw [map_inv₀,map_natCast]
      rw [div_eq_inv_mul,map_mul,map_inv₀,map_natCast,h,constant_mul_coeff]
    rw [hcoeff,map_sub,HahnSeries.coeff_sub,scalarEuler_iterate,scalarEuler_coeff,
      ← sub_mul,he,← mul_assoc,inv_mul_cancel_left₀ hz]
    exact (Integral.integer k).mul (ha m)
  · rw [nsmul_eq_mul,mul_div_cancel₀ _ hp]

theorem Good.sub {a b : L} (ha : Good p a) (hb : Good p b) : Good p (a-b) := by
  intro m
  rw [HahnSeries.coeff_sub]
  exact (ha m).sub (hb m)

theorem Good.sum {a : ι → L} (ha : ∀ i, Good p (a i)) : Good p (∑ i, a i) := by
  intro m
  rw [HahnSeries.coeff_sum]
  exact Integral.sum _ _ fun i _ => ha i m

variable (B : Module.Basis ι QK V)

/-- The rational lattice used to take reductions in the given basis. -/
def basisLattice (p : ℕ) [Fact p.Prime] : AddSubgroup V where
  carrier := {v | ∀ i, Good p (baseMap (B.repr v i))}
  zero_mem' := by
    intro i
    simpa using (Good.int (p := p) 0)
  add_mem' := by
    intro u v hu hv i
    rw [map_add,Finsupp.add_apply,map_add]
    exact (hu i).add (hv i)
  neg_mem' := by
    intro u hu i
    rw [map_neg,Finsupp.neg_apply,map_neg]
    simpa using (Good.int (p := p) 0).sub (hu i)

omit [Fintype ι] in
theorem basis_mem (i : ι) : B i ∈ basisLattice B p := by
  classical
  intro j
  rw [Module.Basis.repr_self,Finsupp.single_apply]
  split
  · simpa using (Good.int (p := p) 1)
  · simpa using (Good.int (p := p) 0)

omit [Fintype ι] in
theorem smul_mem_basisLattice (ha : Good p (baseMap a)) {v : V}
    (hv : v ∈ basisLattice B p) : a • v ∈ basisLattice B p := by
  intro i
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul]
  exact ha.mul (hv i)

theorem test_mem_basisLattice (f : V →ₗ[QK] QK)
    (hf : ∀ i, Good p (baseMap (f (B i)))) {v : V}
    (hv : v ∈ basisLattice B p) : Good p (baseMap (f v)) := by
  rw [← B.sum_repr v,map_sum,map_sum]
  apply Good.sum
  intro i
  rw [map_smul,smul_eq_mul,map_mul]
  exact (hv i).mul (hf i)

theorem euler_mem_basisLattice (D : Connection QK V)
    (h : ∀ i, euler D (B i) ∈ basisLattice B p) {v : V}
    (hv : v ∈ basisLattice B p) : euler D v ∈ basisLattice B p := by
  rw [← B.sum_repr v,map_sum]
  apply AddSubgroup.sum_mem
  intro i _
  rw [euler_action]
  exact (basisLattice B p).add_mem
    (smul_mem_basisLattice B ((hv i).euler 1) (basis_mem B i))
    (smul_mem_basisLattice B (hv i) (h i))

theorem eventually_mem (hp : Primes P) (v : V) :
    ∀ᶠ i in atTop, v ∈ @basisLattice V _ _ ι B (P i) ⟨hp.prime i⟩ := by
  change ∀ᶠ i in atTop, ∀ j, Good (P i) (baseMap (B.repr v j))
  exact eventually_all.mpr fun j => hp.rational _

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
