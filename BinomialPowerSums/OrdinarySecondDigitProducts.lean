import BinomialPowerSums.OrdinarySecondDigitEigen
import BinomialPowerSums.OrdinarySecondDigitExtension

/-!
# Separation of products after clearing common denominators

At label `i`, the separate derivative of a cleared monomial depends
affinely on its exponent. The slope is the Wronskian of the numerator
and denominator. Thus all distinct monomials can be separated at
once, with no restriction on the number of companion indices used.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open Finset PowerSeries AperyConstants PrimeJet
open scoped PowerSeries LaurentSeries RatFunc
noncomputable section

local notation "L" => LaurentSeries ℂ

variable {ι κ : Type*} [Fintype ι] {e : ι → ℕ}

def cleared (f g : ι → ℚ⟦X⟧) (b m : ι → ℕ) :=
  ∏ i, (f i)^(m i) * (g i)^(b i-m i)

def slope (f g : ℚ⟦X⟧) : ℚ⟦X⟧ := euler f * g - f * euler g

def speed (f g : ι → ℚ⟦X⟧) (b m : ι → ℕ) (i : ι) : ℚ⟦X⟧ :=
  (m i:ℚ) • slope (f i) (g i) + (b i:ℚ) • (f i * euler (g i))

theorem eigen_cleared (hr : ∀ i,3 ≤ e i) (f g : ι → ℚ⟦X⟧)
    (hf : ∀ i, f i ∈ Algebra.adjoin ℚ (Set.range (ratio (e i))))
    (hg : ∀ i, g i ∈ Algebra.adjoin ℚ (Set.range (ratio (e i))))
    (b m : ι → ℕ) (hm : ∀ i,m i ≤ b i) :
    Eigen e (fun i ↦ f i * g i) (cleared f g b m) (speed f g b m) := by
  classical
  let a (i : ι) := f i * g i
  let v (i j : ι) := if j=i then euler (f i) * g i else 0
  let w (i j : ι) := if j=i then f i * euler (g i) else 0
  have h (i : ι) : 2 ≤ e i := by have := hr i; omega
  have hx (i : ι) : Eigen e a (f i) (v i) := by
    refine ⟨_,individual i (h i) (hf i),?_⟩
    intro j
    by_cases hj : j=i
    · subst j; simp only [a,v,if_true]; ring
    · simp [v,hj]
  have hy (i : ι) : Eigen e a (g i) (w i) := by
    refine ⟨_,individual i (h i) (hg i),?_⟩
    intro j
    by_cases hj : j=i
    · subst j; simp only [a,w,if_true]; ring
    · simp [w,hj]
  have he : speed f g b m = ∑ i, (m i • v i + (b i-m i) • w i) := by
    funext j
    rw [Finset.sum_apply,sum_eq_single_of_mem j (mem_univ _)]
    · simp only [Pi.add_apply,Pi.smul_apply,v,w,if_true,speed,slope]
      simp only [
        PowerSeries.smul_eq_C_mul, nsmul_eq_mul,map_natCast,Nat.cast_sub (hm j)]
      ring
    · intro i _ hi
      simp [v,w,Ne.symm hi]
  rw [he]
  exact Eigen.prod _ _ _ (fun i _ ↦ ((hx i).pow _).mul ((hy i).pow _))

theorem cleared_independent [Fintype κ]
    (he : Function.Injective e) (hr : ∀ i,3 ≤ e i) (f g : ι → ℚ⟦X⟧)
    (hf : ∀ i, f i ∈ Algebra.adjoin ℚ (Set.range (ratio (e i))))
    (hg : ∀ i, g i ∈ Algebra.adjoin ℚ (Set.range (ratio (e i))))
    (hu : ∀ i, slope (f i) (g i) ≠ 0)
    (b : ι → ℕ) (m : κ → ι → ℕ) (hm : ∀ k i,m k i ≤ b i) (hmi : Function.Injective m) :
    LinearIndependent (field seeds) (fun k ↦ (liftQ (cleared f g b (m k)) : L)) := by
  have h (k : κ) := eigen_cleared hr f g hf hg b (m k) (hm k)
  choose t ht hv using fun k ↦ h k
  refine combined_linear _ t ht (eigen_independent he hr h ?_ ?_)
  · intro k
    apply prod_ne_zero_iff.mpr
    intro i _
    have hx : f i ≠ 0 := fun hh ↦ hu i (by simp [hh,slope,euler])
    have hy : g i ≠ 0 := fun hh ↦ hu i (by simp [hh,slope,euler])
    exact mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)
  · intro k l hkl
    obtain ⟨i,hi⟩ : ∃ i, m k i ≠ m l i := Function.ne_iff.mp (hmi.ne hkl)
    refine ⟨i,slope (f i) (g i),fun j ↦ (m j i:ℚ),hu i,by dsimp; exact_mod_cast hi,?_⟩
    intro j
    rw [speed,speed,add_sub_add_right_eq_sub,sub_smul]

end
end BinomialPowerSums.Coincident.DigitTangent
