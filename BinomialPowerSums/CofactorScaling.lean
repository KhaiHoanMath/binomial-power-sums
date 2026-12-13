import BinomialPowerSums.CofactorDivisibilityEvaluation
import BinomialPowerSums.CertificateSupport

/-!
# Attaining a prescribed upper bound on the row degree

Multiplication of the entire row by a common monomial attains the
prescribed degree. It preserves both nonzero endpoints and every
divisibility already proved for the entries of the row.
-/

namespace BinomialPowerSums.Cofactor

open Finset Polynomial RationalCertificate

/-- Pick a nonzero entry attaining the maximum, including when the row
degree is zero. -/
private theorem rowDegree_attained {m : ℕ} (p : Fin (m+1) → ℚ[X]) (h0 : p 0 ≠ 0) :
    ∃ i, p i ≠ 0 ∧ rowDegree p = (p i).natDegree := by
  classical
  let S := univ.filter (fun i ↦ p i ≠ 0)
  obtain ⟨i,hi,hmax⟩ := S.exists_max_image (fun j ↦ (p j).natDegree)
    ⟨0, mem_filter.mpr ⟨mem_univ _, h0⟩⟩
  refine ⟨i, (mem_filter.mp hi).2, le_antisymm ?_ (le_sup (f := fun j ↦ (p j).natDegree)
    (mem_univ i))⟩
  apply Finset.sup_le
  intro j _
  by_cases hj : p j = 0
  · simp [hj]
  · exact hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩)

/-- The common scaling has exactly the requested row degree. -/
theorem scale_degree {m : ℕ} {D : ℤ} (p : Fin (m+1) → ℚ[X])
    (h0 : p 0 ≠ 0) (hl : p (Fin.last m) ≠ 0)
    (hd : ∀ i, p i ≠ 0 → ((p i).natDegree : ℤ) ≤ D) :
    ∃ a : ℚ[X], (a * p 0 ≠ 0) ∧ (a * p (Fin.last m) ≠ 0) ∧
      ((RationalCertificate.rowDegree (fun i ↦ a * p i) : ℕ) : ℤ) = D := by
  obtain ⟨i,hi,he⟩ := rowDegree_attained p h0
  let a : ℚ[X] := X ^ (D.toNat - rowDegree p)
  have ha : a ≠ 0 := pow_ne_zero _ X_ne_zero
  refine ⟨a, mul_ne_zero ha h0, mul_ne_zero ha hl, ?_⟩
  have hdeg : rowDegree (fun j ↦ a * p j) = a.natDegree + rowDegree p := by
    apply le_antisymm
    · apply Finset.sup_le
      intro j _
      exact natDegree_mul_le.trans (Nat.add_le_add_left
        (le_sup (f := fun k ↦ (p k).natDegree) (mem_univ j)) _)
    · rw [he, ← natDegree_mul ha hi]
      exact le_sup (f := fun k ↦ (a * p k).natDegree) (mem_univ i)
  have hle := hd i hi
  rw [hdeg, show a.natDegree = D.toNat - rowDegree p by simp [a]]
  omega

/-- Read the factor at the negative row `-j` from the residual product. -/
theorem residual_at_row {r q m j i : ℕ} {P : ℚ[X]} (hj : 0 < j)
    (hj' : j ≤ q*m)
    (hp : factorProduct (q*m) (fun M ↦ residualOrder r q M i (q*m-M)) ∣ P) :
    (X + (j:ℚ[X])) ^ residualOrder r q (q*m-j) i j ∣ P := by
  have h : q*m-j ∈ range (q*m) := mem_range.mpr (by omega)
  have hd := dvd_prod_of_mem
    (fun M ↦ rowFactor (q*m) M ^ residualOrder r q M i (q*m-M)) h
  simpa [rowFactor, Nat.sub_sub_self hj'] using hd.trans hp

end BinomialPowerSums.Cofactor
