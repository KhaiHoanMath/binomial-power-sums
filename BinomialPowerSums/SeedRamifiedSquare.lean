import BinomialPowerSums.SeedRamifiedSquareRank

/-! # A square logarithmic gauge of minimal rank

A rectangular logarithmic realization can always be replaced by a
square one over the same ramified field, with a constant nilpotent
matrix and the same bound. Thus the frame criterion is equivalent to
the existence of a full logarithmic lattice, also in the usual rank-sized
form. The square matrix is obtained by evaluating a solution basis at
zero in the formal logarithm, keeping all Laurent coefficients.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified.Square

open QuarticJet QuarticJet.Frobenius PrimeJet CompanionJets PeriodSubquotient RelativePeriodAlgebra
open scoped Differential PowerSeries LaurentSeries RatFunc Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
local notation "QK" => RatFunc ℚ
local notation "z" => (RatFunc.X : QK)
attribute [local instance] instDifferentialL
attribute [local instance] instCharZeroL

open Polynomial
local notation "E" => QuarticJet.Frobenius.LogField
local notation "inc" => (@algebraMap (Polynomial L) (RatFunc L)
  (inferInstance : CommSemiring (Polynomial L)) (inferInstance : Semiring (RatFunc L)) inferInstance)

variable {e b n : ℕ} {he : 0 < e} {c : ℂ} {hc : c ≠ 0}

open Exponential
local notation "oneC" => (one_ne_zero : (1 : ℂ) ≠ 0)
variable {V : Type} [AddCommGroup V] [Module QK V] {D : Connection QK V}

local notation "cL" => (algebraMap ℂ L)

/-- A square constant-residue realization on a specified finite cover. -/
def NormalForm (he : 0 < e) (D : Connection QK V) (b : ℕ) : Prop :=
  ∃ (n : ℕ) (F : Frame he n n V) (N : Matrix (Fin n) (Fin n) ℂ),
    F.IsLogarithmic D (PowerSeries.C N) ∧ N^b = 0

theorem NormalForm.hasFrameAt (h : NormalForm he D b) : HasFrameAt he D b := by
  obtain ⟨n,F,N,h,hn⟩ := h
  exact ⟨n,n,F,_,h,by rw [PowerSeries.coeff_C,if_pos rfl,hn]⟩

section GivenSolutions

variable [Algebra QK E] [Differential E] (h : IsCover he oneC)
include h

theorem normalForm_of_family (B : Module.Basis (Fin n) QK V)
    {f : Fin n → V →ₗ[QK] E} (hi : LinearIndependent E f) (hf : ∀ i, D.IsSolution (f i))
    (hpoly : ∀ i v, ∃ p : L[X], f i v = inc p ∧ ∀ k, b ≤ k → p.coeff k = 0) :
    NormalForm he D b := by
  choose p hp hdeg using hpoly
  let P : Fin n → V →+ L[X] := fun i => {
    toFun := p i
    map_zero' := (RatFunc.algebraMap_injective L) (by rw [← hp,map_zero,map_zero])
    map_add' := fun v w => (RatFunc.algebraMap_injective L)
      (by rw [← hp,map_add,map_add,← hp,← hp]) }
  have hv (i v) : inc (P i v) = f i v := (hp i v).symm
  obtain ⟨N,hN⟩ := derivative_matrix h B hi hf hv
  have hrank (c : Fin n → L) (hc : ∀ i, ∑ j, P i (B j) * C (c j) = 0) : c = 0 := by
    have hz (i) : ∑ j, f i (B j) * coefficient (c j) = 0 := by
      have h' := congrArg (inc) (hc i)
      simp only [map_sum,map_mul,hv,RatFunc.algebraMap_C,map_zero] at h'
      exact h'
    have heq := full_rank B hi (fun j => coefficient (c j)) hz
    funext j
    apply coefficient.injective
    rw [Pi.zero_apply,map_zero]
    exact congrFun heq j
  obtain ⟨⟨H,hH⟩,hn⟩ := inverse_and_nilpotent B P hN hdeg hrank
  let F : Frame he n n V := ⟨B,matrix B P 0,H,hH⟩
  have hc (v : V) (i) : F.coord v i = (P i v).coeff 0 := by
    change (matrix B P 0).mulVec (fun j => pull he (baseMap (B.repr v j))) i = _
    conv_rhs => rw [← B.sum_repr v]
    rw [Matrix.mulVec_apply,dotProduct,map_sum,finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [scalar h (hv i),coeff_C_mul,mul_comm]
    rfl
  refine ⟨n,F,N,?_,hn⟩
  intro v i
  have ht := congrArg (fun p : L[X] => p.coeff 0) ((horizontal_iff h (hv i)).mp (hf i) v)
  simp only [total_coeff,Nat.cast_zero,zero_add,one_mul,coeff_C_mul] at ht
  rw [hc,hc,← ht]
  congr 1
  have hd := congrArg (fun p : L[X] => p.coeff 0) (hN i v)
  simp only [coeff_derivative,zero_add,Nat.cast_zero,mul_one,finsetSum_coeff,coeff_C_mul] at hd
  rw [hd,Matrix.mulVec_apply,dotProduct]
  simp only [Matrix.row,series_C_entry,hc]

end GivenSolutions

/-- Equivalence on the same cover and at the same bound. -/
theorem normalForm_iff : NormalForm he D b ↔ HasFrameAt he D b := by
  refine ⟨NormalForm.hasFrameAt,fun h => ?_⟩
  obtain ⟨hfin,hmon⟩ := hasFrameAt_iff.mp h
  let := Standard.algebra he
  let := Standard.differential he
  obtain ⟨u,hu,hi⟩ := independent_solutions hmon.1
  obtain ⟨m,hm,hv⟩ := hmon.2
  apply normalForm_of_family (Standard.cover he) (Module.finBasis QK V) hi hu
  intro i v
  exact polynomial_of_variation hm (σ := Standard.turn he) (F := L)
    (FormalLog.turn_coefficient L) (FormalLog.turn_log L) _ (hv _ (hu i) v)

end
end BinomialPowerSums.GeometricObstruction.Ramified.Square
