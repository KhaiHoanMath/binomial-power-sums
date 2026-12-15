import BinomialPowerSums.GeometricDegreeArithmetic
import Mathlib.Data.Nat.Choose.Dvd

/-! # The characteristic-p Cartan homotopy

A Lie derivative on a ring of relative forms is a derivation, also
after p iterations in characteristic p. For a local lift δ of the Euler
derivation, the vertical vector field δ−δ^p gives a contraction. Checking
its defining formula on differentials of functions suffices to construct
the homotopy for the curvature on *all* forms. The ring of forms need
not be commutative.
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

open Finset

section Leibniz

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- The iterated Leibniz rule with different operators in the two slots. -/
theorem iterate_action (U : A →+ A) (T : B →+ B) (m : A → B → B)
    (h : ∀ x y, T (m x y) = m (U x) y + m x (T y)) (n : ℕ) (x : A) (y : B) :
    T^[n] (m x y) = ∑ i ∈ range (n+1),
      n.choose i • m (U^[n-i] x) (T^[i] y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he :
        (∑ i ∈ range (n+1), n.choose i • m (U (U^[n-i] x)) (T^[i] y)) =
        (∑ i ∈ range (n+1), n.choose (i+1) • m (U^[n-i] x) (T (T^[i] y))) +
          m (U (U^[n] x)) y := by
      rw [sum_range_succ' _ n,Nat.choose_zero_right,one_smul,Nat.sub_zero]
      congr 1
      rw [sum_range_succ _ n,Nat.choose_succ_self,zero_smul,add_zero]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [Function.iterate_succ_apply' T,← Function.iterate_succ_apply' U,
        show (n-(i+1)).succ = n-i by omega]
    rw [Function.iterate_succ_apply',ih,map_sum]
    simp only [map_nsmul,h,smul_add,sum_add_distrib]
    rw [he,sum_range_succ' (fun i => (n+1).choose i • m (U^[n+1-i] x) (T^[i] y)) (n+1)]
    simp only [Nat.choose_succ_succ,Nat.succ_sub_succ,Nat.choose_zero_right,one_smul,
      Nat.sub_zero,Function.iterate_zero_apply,Function.iterate_succ_apply',add_smul,sum_add_distrib]
    abel

/-- In characteristic p the intermediate Leibniz coefficients vanish. -/
theorem prime_action (U : A →+ A) (T : B →+ B) (m : A → B → B)
    (h : ∀ x y, T (m x y) = m (U x) y + m x (T y))
    {p : ℕ} (hp : p.Prime) (hchar : ∀ z : B, p • z = 0) (x : A) (y : B) :
    T^[p] (m x y) = m (U^[p] x) y + m x (T^[p] y) := by
  rw [iterate_action U T m h,sum_range_succ,Nat.choose_self,Nat.sub_self,one_smul,
    Function.iterate_zero_apply]
  congr 1
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hp.pos)]
  · simp
  · intro i hi hne
    obtain ⟨k,hk⟩ := hp.dvd_choose_self hne (mem_range.mp hi)
    rw [hk,mul_comm,mul_smul,hchar,smul_zero]

end Leibniz

/-- Local Cartan calculus on a possibly noncommutative ring of forms.
The sign automorphism is multiplication by (−1)^degree. The set of
functions, together with their differentials, generates the ring. -/
structure Calculus (p : ℕ) (A : Type) [Ring A] where
  killed : ∀ x : A, p • x = 0
  functions : Set A
  sign : A →+* A
  d : A →+ A
  contraction : A →+ A
  lie : A →+ A
  generated : Subring.closure (functions ∪ d '' functions) = ⊤
  sign_sign : ∀ x, sign (sign x) = x
  d_sign : ∀ x, d (sign x) = -sign (d x)
  contraction_sign : ∀ x, contraction (sign x) = -sign (contraction x)
  d_mul : ∀ x y, d (x*y) = d x * y + sign x * d y
  contraction_mul : ∀ x y, contraction (x*y) = contraction x * y + sign x * contraction y
  lie_mul : ∀ x y, lie (x*y) = lie x * y + x * lie y
  square_zero : ∀ x, d (d x) = 0
  lie_d : ∀ x, lie (d x) = d (lie x)
  contraction_zero : ∀ x ∈ functions, contraction x = 0
  contraction_d : ∀ x ∈ functions, contraction (d x) = lie x - lie^[p] x

namespace Calculus

variable {A : Type} [Ring A] {p : ℕ} (G : Calculus p A)

theorem curvature_mul (hp : p.Prime) (x y : A) :
    G.lie (x*y) - G.lie^[p] (x*y) =
      (G.lie x - G.lie^[p] x) * y + x * (G.lie y - G.lie^[p] y) := by
  rw [G.lie_mul,prime_action G.lie G.lie (· * ·) G.lie_mul hp G.killed,sub_mul,mul_sub]
  abel

theorem homotopy_mul (x y : A) :
    G.d (G.contraction (x*y)) + G.contraction (G.d (x*y)) =
      (G.d (G.contraction x) + G.contraction (G.d x)) * y +
        x * (G.d (G.contraction y) + G.contraction (G.d y)) := by
  simp only [G.contraction_mul,G.d_mul,map_add,G.sign_sign,G.d_sign,
    G.contraction_sign,neg_mul,add_mul,mul_add]
  abel

/-- The curvature is null-homotopic on the local de Rham complex. -/
theorem cartan (hp : p.Prime) (x : A) :
    G.lie x - G.lie^[p] x = G.d (G.contraction x) + G.contraction (G.d x) := by
  have hx : x ∈ Subring.closure (G.functions ∪ G.d '' G.functions) := by
    rw [G.generated]
    exact Subring.mem_top _
  have hpow (n : ℕ) (x y : A) : G.lie^[n] (x+y) = G.lie^[n] x + G.lie^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]
  have hz (n : ℕ) : G.lie^[n] 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,map_zero]
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨y,hy,rfl⟩
    · rw [G.contraction_zero _ hx,map_zero,zero_add,G.contraction_d _ hx]
    · have hcomm : Function.Commute G.lie G.d := G.lie_d
      rw [G.contraction_d _ hy,G.square_zero,map_zero,add_zero,map_sub,G.lie_d,
        hcomm.iterate_left p y]
  | zero => simp [hz]
  | one =>
    have h := G.curvature_mul hp 1 1
    have h' := G.homotopy_mul 1 1
    simp only [one_mul,mul_one] at h h'
    exact (left_eq_add.mp h).trans (left_eq_add.mp h').symm
  | add x y _ _ hx hy =>
    simp only [map_add,hpow]
    rw [add_sub_add_comm,hx,hy]
    abel
  | neg x _ hx =>
    have hn : G.lie^[p] (-x) = -G.lie^[p] x := by
      apply eq_neg_of_add_eq_zero_right
      rw [← hpow,add_neg_cancel,hz]
    simp only [map_neg,hn]
    rw [show -G.lie x - -G.lie^[p] x = -(G.lie x - G.lie^[p] x) by abel,hx]
    abel
  | mul x y _ _ hx hy => rw [G.curvature_mul hp,G.homotopy_mul,hx,hy]

end Calculus

end
end BinomialPowerSums.GeometricObstruction.Ramified.Arithmetic
