import BinomialPowerSums.CoincidentHarmonicNormalized
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Evaluating formal relations after clearing all seed denominators

Only the numerator and denominator power series are required to converge.
The formal quotient itself need not converge at the evaluation point.
This distinction permits continuation along a positive real interval
without assuming that the seeds have no complex zeros.
-/
namespace BinomialPowerSums.Coincident.RealEvaluation
open Finset PowerSeries
open scoped PowerSeries
noncomputable section

def HasValue (x : ℝ) (f : ℚ⟦X⟧) (v : ℝ) : Prop :=
  HasSum (fun n ↦ ((coeff n f:ℚ):ℝ)*x^n) v

variable {x u v : ℝ} {f g : ℚ⟦X⟧}

theorem HasValue.mul (hf : HasValue x f u) (hg : HasValue x g v) :
    HasValue x (f*g) (u*v) := by
  unfold HasValue at *
  have he : (fun n ↦ ((coeff n (f*g):ℚ):ℝ)*x^n) =
      fun n ↦ ∑ z ∈ antidiagonal n,
        (((coeff z.1 f:ℚ):ℝ)*x^z.1)*(((coeff z.2 g:ℚ):ℝ)*x^z.2) := by
    ext n
    rw [coeff_mul,Rat.cast_sum,sum_mul]
    apply sum_congr rfl
    intro z hz
    rw [Rat.cast_mul,← mem_antidiagonal.mp hz,pow_add]
    ring
  rw [he,← hf.tsum_eq,← hg.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf.summable.norm hg.summable.norm]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hf.summable.norm
    hg.summable.norm).of_norm.hasSum

theorem HasValue.add (hf : HasValue x f u) (hg : HasValue x g v) :
    HasValue x (f+g) (u+v) := by
  simpa only [HasValue,map_add,Rat.cast_add,add_mul] using HasSum.add hf hg

theorem HasValue.sub (hf : HasValue x f u) (hg : HasValue x g v) :
    HasValue x (f-g) (u-v) := by
  simpa only [HasValue,map_sub,Rat.cast_sub,sub_mul] using HasSum.sub hf hg

theorem HasValue.smul (hf : HasValue x f u) (a : ℚ) :
    HasValue x (a • f) ((a:ℝ)*u) := by
  simpa only [HasValue,map_smul,smul_eq_mul,Rat.cast_mul,mul_assoc] using hf.mul_left (a:ℝ)

theorem zero (x : ℝ) : HasValue x 0 0 := by simp [HasValue]

theorem one (x : ℝ) : HasValue x 1 1 := by
  unfold HasValue
  apply (hasSum_ite_eq (0:ℕ) (1:ℝ)).congr_fun
  intro n
  by_cases hn : n=0 <;> simp [coeff_one,hn]

theorem HasValue.finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ⟦X⟧) (v : ι → ℝ)
    (h : ∀ i ∈ s, HasValue x (f i) (v i)) :
    HasValue x (∑ i ∈ s,f i) (∑ i ∈ s,v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero x
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj ↦ h j (mem_insert_of_mem hj)))

theorem HasValue.finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ⟦X⟧) (v : ι → ℝ)
    (h : ∀ i ∈ s, HasValue x (f i) (v i)) :
    HasValue x (∏ i ∈ s,f i) (∏ i ∈ s,v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one x
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj ↦ h j (mem_insert_of_mem hj)))

/-- A formal linear relation among quotients can be evaluated wherever
all their numerators and denominators converge and the latter are nonzero. -/
theorem quotient_relation {ι : Type*} (s : Finset ι)
    (q d n : ι → ℚ⟦X⟧) (D N : ι → ℝ) (a : ι → ℚ)
    (hq : ∀ i ∈ s, d i*q i=n i)
    (hd : ∀ i ∈ s, HasValue x (d i) (D i))
    (hn : ∀ i ∈ s, HasValue x (n i) (N i))
    (hD : ∀ i ∈ s, D i ≠ 0)
    (he : ∑ i ∈ s,a i • q i=0) :
    ∑ i ∈ s,(a i:ℝ)*(N i/D i)=0 := by
  classical
  let denominatorProduct := ∏ i ∈ s,d i
  have hterm (i : ι) (hi : i ∈ s) :
      q i*denominatorProduct = n i*∏ j ∈ s.erase i,d j := by
    dsimp only [denominatorProduct]
    rw [← mul_prod_erase s d hi]
    rw [← mul_assoc,mul_comm (q i) (d i),hq i hi]
  have hz : ∑ i ∈ s,a i • (n i*∏ j ∈ s.erase i,d j)=0 := by
    calc
      _ = ∑ i ∈ s,(a i • q i)*denominatorProduct := by
        apply sum_congr rfl
        intro i hi
        rw [smul_mul_assoc,hterm i hi]
      _ = (∑ i ∈ s,a i • q i)*denominatorProduct := (sum_mul ..).symm
      _ = 0 := by rw [he,zero_mul]
  have hv : HasValue x (∑ i ∈ s,a i • (n i*∏ j ∈ s.erase i,d j))
      (∑ i ∈ s,(a i:ℝ)*(N i*∏ j ∈ s.erase i,D j)) := by
    apply HasValue.finset_sum
    intro i hi
    exact ((hn i hi).mul (HasValue.finset_prod _ _ _
      (fun j hj ↦ hd j (mem_of_mem_erase hj)))).smul (a i)
  rw [hz] at hv
  have hzero := HasSum.unique hv (zero x)
  have hp : ∏ i ∈ s,D i ≠ 0 := prod_ne_zero_iff.mpr hD
  apply (mul_eq_zero.mp (show (∑ i ∈ s,(a i:ℝ)*(N i/D i))*(∏ i ∈ s,D i)=0 from ?_)).resolve_right hp
  rw [sum_mul,← hzero]
  apply sum_congr rfl
  intro i hi
  rw [← mul_prod_erase s D hi]
  field_simp [hD i hi]

end
end BinomialPowerSums.Coincident.RealEvaluation
