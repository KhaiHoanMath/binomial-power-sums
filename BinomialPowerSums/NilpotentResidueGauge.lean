import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.NoncommRing

/-!
# The formal gauge of a regular singular system with nilpotent residue

For a matrix power series `A`, nilpotence of its constant term makes every
positive-degree coefficient equation for `θH = A H - H A(0)` invertible.
The normalized gauge is constructed recursively, rather than assumed.
Its power-series constant term is the identity, so the gauge is invertible.

This is local formal algebra. It does not assert that the Gauss--Manin
connection of an arbitrary smooth family admits a logarithmic extension
with a specified bound on its residue.
-/

namespace BinomialPowerSums.NilpotentResidueGauge

open Finset
noncomputable section

section Algebra

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

/-- The commutator with the proposed residue. -/
def commutator (N : R) : Module.End K R :=
  LinearMap.mulLeft K N - LinearMap.mulRight K N

@[simp] theorem commutator_apply (N x : R) :
    commutator (K := K) N x = N*x-x*N := rfl

theorem commutator_nilpotent {N : R} (hN : IsNilpotent N) :
    IsNilpotent (commutator (K := K) N) := by
  apply (LinearMap.commute_mulLeft_right N N).isNilpotent_sub
  · exact (LinearMap.isNilpotent_mulLeft_iff K N).mpr hN
  · exact (LinearMap.isNilpotent_mulRight_iff K N).mpr hN

/-- The coefficient equation is invertible whenever its scalar is nonzero. -/
theorem resolvent_isUnit {N : R} (hN : IsNilpotent N) {a : K} (ha : a ≠ 0) :
    IsUnit (a • (1 : Module.End K R) - commutator N) := by
  have hu : IsUnit (algebraMap K (Module.End K R) a) :=
    (isUnit_iff_ne_zero.mpr ha).map (algebraMap K (Module.End K R))
  have hc : Commute (-commutator (K := K) N)
      (algebraMap K (Module.End K R) a) := Algebra.commutes a _ |>.symm
  have h := (commutator_nilpotent hN).neg.isUnit_add_left_of_commute hu hc
  simpa only [Algebra.algebraMap_eq_smul_one,sub_eq_add_neg] using h

/-- The inverse used in each positive coefficient of the normalized gauge. -/
def resolvent {N : R} (hN : IsNilpotent N) {a : K} (ha : a ≠ 0) : R ≃ₗ[K] R :=
  LinearEquiv.ofBijective (a • (1 : Module.End K R) - commutator N)
    ((Module.End.isUnit_iff _).mp (resolvent_isUnit hN ha))

@[simp] theorem resolvent_apply {N : R} (hN : IsNilpotent N)
    {a : K} (ha : a ≠ 0) (x : R) :
    resolvent hN ha x = a • x - (N*x-x*N) := rfl

variable [CharZero K]

/-- Coefficients of the uniquely normalized formal gauge. -/
def coefficients (A : ℕ → R) (hA : IsNilpotent (A 0)) : ℕ → R
  | 0 => 1
  | n+1 => (resolvent (K := K) (a := ((n+1 : ℕ) : K)) hA
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))).symm
      (∑ j : Fin (n+1), A (n+1-j.val) * coefficients A hA j.val)
termination_by n => n

@[simp] theorem coefficients_zero (A : ℕ → R) (hA : IsNilpotent (A 0)) :
    coefficients (K := K) A hA 0 = 1 := by rw [coefficients]

theorem coefficients_equation (A : ℕ → R) (hA : IsNilpotent (A 0)) (n : ℕ) :
    (n : K) • coefficients (K := K) A hA n =
      (∑ j : Fin (n+1), A (n-j.val) * coefficients (K := K) A hA j.val) -
        coefficients (K := K) A hA n * A 0 := by
  cases n with
  | zero => simp
  | succ n =>
    have h : (resolvent (K := K) (a := ((n+1 : ℕ) : K)) hA
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))) (coefficients (K := K) A hA (n+1)) =
        ∑ j : Fin (n+1), A (n+1-j.val) * coefficients (K := K) A hA j.val := by
      rw [coefficients,LinearEquiv.apply_symm_apply]
    change ((n+1 : ℕ) : K) • coefficients (K := K) A hA (n+1) -
      (A 0 * coefficients (K := K) A hA (n+1) - coefficients (K := K) A hA (n+1) * A 0) = _ at h
    rw [Fin.sum_univ_castSucc]
    simpa only [Fin.val_castSucc,Fin.val_last,Nat.sub_self] using
      (sub_eq_iff_eq_add.mp h).trans (by noncomm_ring)

/-- No choice remains once the constant coefficient is fixed to one. -/
theorem coefficients_unique (A : ℕ → R) (hA : IsNilpotent (A 0)) (H : ℕ → R)
    (hzero : H 0 = 1)
    (hH : ∀ n : ℕ, (n : K) • H n =
      (∑ j : Fin (n+1), A (n-j.val) * H j.val) - H n * A 0) :
    H = coefficients (K := K) A hA := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coefficients_zero] using hzero
    | succ n =>
      apply (resolvent (K := K) (a := ((n+1 : ℕ) : K)) hA
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))).injective
      have he := hH (n+1)
      rw [Fin.sum_univ_castSucc] at he
      simp only [Fin.val_castSucc,Fin.val_last,Nat.sub_self] at he
      rw [coefficients,resolvent_apply,LinearEquiv.apply_symm_apply]
      have hs : (∑ j : Fin (n+1), A (n+1-j.val) * H j.val) =
          ∑ j : Fin (n+1), A (n+1-j.val) * coefficients (K := K) A hA j.val := by
        apply Finset.sum_congr rfl
        intro j _
        rw [ih j.val j.isLt]
      rw [he,hs]
      noncomm_ring

end Algebra

end
end BinomialPowerSums.NilpotentResidueGauge
