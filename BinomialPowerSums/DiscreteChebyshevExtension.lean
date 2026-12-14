import BinomialPowerSums.DiscreteChebyshev
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Uniform extension of a fixed independent initial block

An invertible initial coefficient block can be retained while arbitrarily
many further samples are prescribed above a single cardinality-dependent
threshold. The Schur complement subtracts only slower exponential rates.
-/

namespace BinomialPowerSums.DiscreteChebyshev
open Finset Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

private theorem lower_rate_limit (f : ℕ → ℝ) (a ρ μ : ℝ)
    (hρ : 0 < ρ) (hμ : ρ < μ)
    (hf : Tendsto (fun r ↦ f r/ρ^r) atTop (𝓝 a)) :
    Tendsto (fun r ↦ f r/μ^r) atTop (𝓝 0) := by
  have hμpos : 0 < μ := hρ.trans hμ
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (le_of_lt (div_pos hρ hμpos)) ((div_lt_one hμpos).mpr hμ)
  have h := hf.mul hp
  simp only [mul_zero] at h
  convert h using 1
  funext r
  rw [div_pow]
  field_simp [hρ.ne',hμpos.ne']

/-- Preserve any fixed invertible initial block while adjoining every
sufficiently large increasing sample tuple of a prescribed finite size. -/
theorem uniform_extension (f : ℕ → ℕ → ℝ) (ρ a : ℕ → ℝ)
    (hρ : StrictMono ρ) (hρpos : ∀ k,0 < ρ k) (hapos : ∀ k,0 < a k)
    (hlim : ∀ k,Tendsto (fun r ↦ f k r/(ρ k)^r) atTop (𝓝 (a k)))
    (m n : ℕ) (s : Fin m → ℕ)
    (hs : Matrix.det (fun i j : Fin m ↦ f j.val (s i)) ≠ 0) :
    ∃ N : ℕ,∀ t : Fin n → ℕ,StrictMono t → (∀ i,N ≤ t i) →
      LinearIndependent ℝ
        (fun z : Fin m ⊕ Fin n ↦ fun k : ℕ ↦ f k (Sum.elim s t z)) := by
  classical
  let A : Matrix (Fin m) (Fin m) ℝ := fun i j ↦ f j.val (s i)
  let B : Matrix (Fin m) (Fin n) ℝ := fun i j ↦ f (m+j.val) (s i)
  let : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hs)
  let E := ⅟A*B
  let g : Fin n → ℕ → ℝ := fun j r ↦
    f (m+j.val) r-∑ i : Fin m,f i.val r*E i j
  have hg (j : Fin n) : Tendsto
      (fun r ↦ g j r/(ρ (m+j.val))^r) atTop (𝓝 (a (m+j.val))) := by
    have hi (i : Fin m) : Tendsto
        (fun r ↦ f i.val r*E i j/(ρ (m+j.val))^r) atTop (𝓝 0) := by
      have h := (lower_rate_limit (f i.val) (a i.val) (ρ i.val) (ρ (m+j.val))
        (hρpos _) (hρ (by omega)) (hlim _)).mul_const (E i j)
      simp only [zero_mul] at h
      convert h using 1
      funext r
      ring
    have h := (hlim (m+j.val)).sub (tendsto_finsetSum univ (fun i _ ↦ hi i))
    simp only [sum_const_zero,sub_zero] at h
    convert h using 1
    funext r
    simp only [g,div_eq_mul_inv,sub_mul,Finset.sum_mul]
  obtain ⟨N,hN⟩ := eventually_positive g (fun j ↦ ρ (m+j.val))
    (fun j ↦ a (m+j.val)) (by intro i j hij; exact hρ (by omega))
    (fun _ ↦ hρpos _) (fun _ ↦ hapos _) hg
  refine ⟨N,fun t ht hT ↦ ?_⟩
  let C : Matrix (Fin n) (Fin m) ℝ := fun i j ↦ f j.val (t i)
  let D : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ f (m+j.val) (t i)
  have hschur : D-C*⅟A*B=(fun i j ↦ g j (t i)) := by
    rw [Matrix.mul_assoc]
    rfl
  have hd : (Matrix.fromBlocks A B C D).det ≠ 0 := by
    rw [Matrix.det_fromBlocks₁₁,hschur]
    exact mul_ne_zero hs (hN t ht hT).ne'
  let P : (ℕ → ℝ) →ₗ[ℝ] ((Fin m ⊕ Fin n) → ℝ) :=
    LinearMap.pi fun z ↦ LinearMap.proj (Sum.elim Fin.val (fun j ↦ m+j.val) z)
  apply LinearIndependent.of_comp P
  have he : (fun z : Fin m ⊕ Fin n ↦ P (fun k ↦ f k (Sum.elim s t z))) =
      Matrix.row (Matrix.fromBlocks A B C D) := by
    funext z w
    cases z <;> cases w <;> rfl
  change LinearIndependent ℝ (fun z ↦ P (fun k ↦ f k (Sum.elim s t z)))
  rw [he]
  exact Matrix.linearIndependent_rows_of_det_ne_zero hd

end
end BinomialPowerSums.DiscreteChebyshev
