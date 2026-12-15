import BinomialPowerSums.OrdinarySecondDigitSpan

/-!
# Simultaneous eigenvectors of the separate digit directions

A common denominator makes the eigenvalue identity meaningful
directly in the formal series ring. Distinct eigenvalues separate
terms in any rational linear relation.
-/

namespace BinomialPowerSums.Coincident.DigitTangent

open Finset PowerSeries
open scoped PowerSeries
noncomputable section

variable {ι κ : Type*} [Fintype ι] {e : ι → ℕ}

/-- The logarithmic derivatives of `f` in the separate directions
are the entries of `v` after multiplying by `a`. -/
def Eigen (e : ι → ℕ) (a : ι → ℚ⟦X⟧) (f : ℚ⟦X⟧) (v : ι → ℚ⟦X⟧) : Prop :=
  ∃ t, Combined e f t ∧ ∀ i,a i * t i = v i * f

variable {a v w : ι → ℚ⟦X⟧} {f g : ℚ⟦X⟧}

theorem Eigen.one : Eigen e a 1 0 :=
  ⟨0,Combined.one,by simp⟩

theorem Eigen.mul (hf : Eigen e a f v) (hg : Eigen e a g w) :
    Eigen e a (f*g) (v+w) := by
  obtain ⟨t,ht,h⟩ := hf
  obtain ⟨u,hu,k⟩ := hg
  refine ⟨_,ht.mul hu,?_⟩
  intro i
  rw [Pi.add_apply]
  linear_combination g * h i + f * k i

theorem Eigen.pow (hf : Eigen e a f v) (m : ℕ) :
    Eigen e a (f^m) (m • v) := by
  induction m with
  | zero => simpa using Eigen.one (e:=e) (a:=a)
  | succ m ih => rw [pow_succ,succ_nsmul]; exact ih.mul hf

theorem Eigen.prod (s : Finset κ) (F : κ → ℚ⟦X⟧) (V : κ → ι → ℚ⟦X⟧)
    (h : ∀ k ∈ s, Eigen e a (F k) (V k)) :
    Eigen e a (∏ k ∈ s,F k) (∑ k ∈ s,V k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty]; exact Eigen.one
  | insert k s hk ih =>
    rw [prod_insert hk,sum_insert hk]
    exact (h k (mem_insert_self ..)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

variable {F : κ → ℚ⟦X⟧} {V : κ → ι → ℚ⟦X⟧}

theorem eigen_relation (he : Function.Injective e) (hr : ∀ i,3 ≤ e i)
    (h : ∀ k, Eigen e a (F k) (V k)) (s : Finset κ) (c : κ → ℚ)
    (hrel : ∑ k ∈ s,c k • F k = 0) (i : ι) :
    ∑ k ∈ s, V k i * (c k • F k) = 0 := by
  choose T hT ht using h
  have hh : Combined e (∑ k ∈ s,c k • F k) (∑ k ∈ s, c k • T k) := by
    apply Combined.sum
    intro k _
    convert (Combined.constant (e:=e) (c k)).mul (hT k) using 1
    · rw [PowerSeries.smul_eq_C_mul]
    · funext j
      simp [PowerSeries.smul_eq_C_mul]
  rw [hrel] at hh
  have hv := congrFun (hh.zero_tangent he hr) i
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] at hv
  refine Eq.trans ?_ ((congrArg (a i * ·) hv).trans (mul_zero _))
  rw [Finset.mul_sum]
  exact sum_congr rfl fun k _ ↦ by rw [mul_smul_comm,mul_smul_comm,ht]

theorem eigen_independent (he : Function.Injective e) (hr : ∀ i,3 ≤ e i)
    (h : ∀ k, Eigen e a (F k) (V k)) (hne : ∀ k, F k ≠ 0)
    (hd : ∀ k l, k ≠ l → ∃ i u, ∃ q : κ → ℚ, u ≠ (0:ℚ⟦X⟧) ∧ q k ≠ q l ∧
      ∀ j, V j i - V l i = (q j - q l : ℚ) • u) :
    LinearIndependent ℚ F := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro c hrel k hk
    by_cases hother : ∃ l ∈ s,k ≠ l
    · obtain ⟨l,hl,hkl⟩ := hother
      obtain ⟨i,u,q,hu,hq,hv⟩ := hd k l hkl
      let d (j : κ) := (q j-q l)*c j
      have hs : ∑ j ∈ s,d j • F j = 0 := by
        apply mul_left_cancel₀ hu
        rw [mul_zero,Finset.mul_sum]
        have hh := eigen_relation he hr h s c hrel i
        refine Eq.trans ?_ ((congrArg₂ (· - ·) hh (congrArg (V l i * ·) hrel)).trans (by simp))
        rw [Finset.mul_sum,← sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        rw [← sub_mul,hv]
        simp only [d,mul_smul,mul_smul_comm,smul_mul_assoc]
        exact smul_comm _ _ _
      have hsl : ∑ j ∈ s.erase l,d j • F j = 0 := by
        rw [← sum_erase_add _ _ hl] at hs
        simpa [d] using hs
      have hc := ih (s.erase l) (erase_ssubset hl) d hsl k (mem_erase.mpr ⟨hkl,hk⟩)
      exact (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr hq)
    · have heq : s = {k} := by
        ext j
        simp only [mem_singleton]
        exact ⟨fun hj ↦ (not_ne_iff.mp (fun h ↦ hother ⟨j,hj,h⟩)).symm,fun hj ↦ hj ▸ hk⟩
      rw [heq,sum_singleton] at hrel
      exact (smul_eq_zero.mp hrel).resolve_right (hne k)

end
end BinomialPowerSums.Coincident.DigitTangent
