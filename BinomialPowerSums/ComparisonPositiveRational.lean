import BinomialPowerSums.ComparisonPositiveGrowth

/-! # Taylor growth for inverses and rational coefficients

Inversion of a unit needs only the original inverse. The recursion at
order n≥1 uses orders i<n of the inverse, while the positive order n−i
of the other factor absorbs both its constant degree term and the one
extra inverse. This keeps the bound linear in n.
-/

namespace BinomialPowerSums.AffineComparison
open PeriodSubquotient RelativePeriodAlgebra GeometricObstruction.Ramified.Arithmetic
open scoped Differential Classical
noncomputable section
local notation "K" => RatFunc ℚ
local notation "z" => (RatFunc.X : K)
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {A : Type} [CommRing A] [Algebra K A] (P : Derivation ℤ A A)
  (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′)

local notation "T" => taylor (functions P hP)

namespace Moderate

variable {P hP} {x y : A}

theorem inverse (hx : Moderate P hP x) (hxy : x*y = 1) : Moderate P hP y := by
  obtain ⟨s,c,hc⟩ := hx
  let q := 2*c+1
  refine ⟨insert y s,q,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [taylor_zero]
      exact .raise (by unfold q; omega : 1 ≤ _) (.atom _ (Finset.mem_insert_self ..))
    | succ n =>
      have he := taylor_mul P hP x y (n+1)
      rw [hxy,taylor_vanish P hP (Derivation.map_one_eq_zero _),Finset.sum_range_succ,
        Nat.sub_self,taylor_zero] at he
      let u := ∑ i ∈ Finset.range (n+1), T x (n+1-i) * T y i
      have hy : T y (n+1) = -(y*u) := by
        have he' : u + x * T y (n+1) = 0 := he.symm
        have he'' := congrArg (y * ·) he'
        rw [mul_add,← mul_assoc y x,mul_comm y x,hxy,one_mul,mul_zero] at he''
        exact eq_neg_of_add_eq_zero_left ((add_comm ..).trans he'')
      rw [hy]
      apply Weight.neg
      have hu : Weight (insert y s) (q*(n+1+1)-1) u := by
        apply Weight.sum
        intro i hi
        have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have hb : c*(n+1-i+1) + q*(i+1) ≤ q*(n+1+1)-1 := by
          unfold q
          have h₁ : c*(n+1-i) + c*i = c*(n+1) := by
            rw [← mul_add,Nat.sub_add_cancel (hle.trans (Nat.le_succ n))]
          have h₂ := Nat.mul_le_mul_left c hle
          have h₃ : c*(n+1-i+1) + (2*c+1)*(i+1) + 1 ≤ (2*c+1)*(n+1+1) := by
            nlinarith
          omega
        exact .raise hb (.mul ((hc _).mono (Finset.subset_insert _ _)) (ih i (by omega)))
      apply Weight.raise _ (Weight.mul (Weight.atom y (Finset.mem_insert_self ..)) hu)
      have hpos : 0 < q*(n+1+1) := by unfold q; positivity
      omega

theorem parameter (P : Derivation ℤ A A) (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′) :
    Moderate P hP (algebraMap K A z) := by
  let a := algebraMap K A z
  have h : (functions P hP).deriv a = 1 := by
    change P (algebraMap K A z) = 1
    rw [hP,show Differential.deriv z = 1 from rationalParameter_X,map_one]
  refine ⟨{a},1,fun n => ?_⟩
  match n with
  | 0 =>
    rw [taylor_zero]
    exact .atom _ (Finset.mem_singleton_self _)
  | 1 =>
    have he : taylor (functions P hP) a 1 = a := by
      rw [taylor,Function.iterate_one,h,pow_one,Nat.factorial_one,Nat.cast_one,
        div_one,Algebra.smul_def,mul_one]
    rw [he]
    exact .raise (by decide : 1 ≤ 1*(1+1)) (.atom _ (Finset.mem_singleton_self _))
  | n+2 =>
    have h' : (functions P hP).deriv^[n+2] a = 0 := by
      induction n with
      | zero =>
        rw [Function.iterate_succ_apply',Function.iterate_one,h]
        exact Derivation.map_one_eq_zero P
      | succ n ih => rw [Function.iterate_succ_apply',ih,map_zero]
    change Weight _ _ (taylor (functions P hP) a (n+2))
    rw [taylor,h',smul_zero]
    exact .zero _

theorem polynomial (P : Derivation ℤ A A) (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′)
    (f : Polynomial ℚ) :
    Moderate P hP (algebraMap K A (algebraMap (Polynomial ℚ) K f)) := by
  induction f using Polynomial.induction_on with
  | C c =>
    apply fixed hP
    rw [hP,show Differential.deriv (algebraMap (Polynomial ℚ) K (Polynomial.C c)) = 0 by
      rw [rationalParameter_algebraMap,Polynomial.derivative_C,map_zero],map_zero]
  | add f g hf hg => rw [map_add,map_add]; exact hf.add hg
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,map_mul,RatFunc.algebraMap_X]
    exact ih.mul (parameter P hP)

theorem scalar (P : Derivation ℤ A A) (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′)
    (a : K) : Moderate P hP (algebraMap K A a) := by
  induction a using RatFunc.induction_on with
  | f f g hg =>
    have hg' : algebraMap (Polynomial ℚ) K g ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr hg
    rw [div_eq_mul_inv,map_mul]
    exact (polynomial P hP f).mul ((polynomial P hP g).inverse
      (by rw [← map_mul,mul_inv_cancel₀ hg',map_one]))

end Moderate

end
end BinomialPowerSums.AffineComparison
