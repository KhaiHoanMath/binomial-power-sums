import BinomialPowerSums.PartialPrimeParabolic

/-! # Unit-acceleration curves for a partial prime operation -/

namespace BinomialPowerSums.PartialPrimeFlow.Operation
open PowerSeries PrimeJet ParabolicPolynomial
open scoped PowerSeries
noncomputable section

/-- The unit-acceleration variant permits the usual ordinary harmonic
normalization. The constant half is explicitly in the operation's domain. -/
theorem unit_parabolic_independent (D : PartialPrimeFlow.Operation)
    {ι : Type*} (S : Subalgebra ℂ ℂ⟦X⟧) (hS : D.Silent S)
    (x a : ℚ⟦X⟧) (y b : ι → ℚ⟦X⟧)
    (hx : D.graph x a) (ha : D.graph a 1)
    (hhalf : D.graph (PowerSeries.C (1/2)) 0)
    (hy : ∀ i, D.graph (y i) (b i)) (hb₀ : ∀ i, D.graph (b i) 0)
    (hb : AlgebraicIndependent S (fun i => liftQ (b i))) :
    AlgebraicIndependent S
      (fun i : Option ι => i.elim (liftQ x) (fun j => liftQ (y j))) := by
  let c : S := algebraMap ℂ S (1/2)
  have hc : c≠0 := by
    apply (map_ne_zero (algebraMap ℂ S)).mpr
    norm_num
  let v : Option ι → Polynomial ℚ⟦X⟧ := fun i => i.elim
    (FullPrimeBlocks.parabolic x a (PowerSeries.C (1/2)))
    (fun j => Polynomial.C (y j)+Polynomial.monomial 1 (b j))
  have hv : ∀ i, D.Flow (v i) := by
    rintro (_|i)
    · apply D.parabolic_flow hx
      · convert ha using 1
        rw [two_mul,← map_add]
        norm_num
      · exact hhalf
    · exact D.linear_flow (hy i) (hb₀ i)
  have h₀ : Leading (Polynomial.map liftQ (v none)) 2 (algebraMap S ℂ⟦X⟧ c) := by
    constructor
    · apply Polynomial.natDegree_map_le.trans
      apply Polynomial.natDegree_add_le_of_degree_le
      · apply Polynomial.natDegree_add_le_of_degree_le
        · simp [Polynomial.natDegree_C]
        · exact (Polynomial.natDegree_monomial_le _).trans (by decide)
      · exact Polynomial.natDegree_monomial_le _
    · change (Polynomial.map liftQ
        (FullPrimeBlocks.parabolic x a (PowerSeries.C (1/2)))).coeff 2=_
      simp only [Polynomial.coeff_map,FullPrimeBlocks.parabolic,Polynomial.coeff_add,
        Polynomial.coeff_C,Polynomial.coeff_monomial]
      norm_num
      change liftQ (PowerSeries.C (1/2))=
        algebraMap S ℂ⟦X⟧ (algebraMap ℂ S (1/2))
      rw [← IsScalarTower.algebraMap_apply ℂ S ℂ⟦X⟧]
      simp [liftQ]
  have h₁ (i : ι) : Leading (Polynomial.map liftQ (v (some i))) 1 (liftQ (b i)) := by
    constructor
    · apply Polynomial.natDegree_map_le.trans
      apply Polynomial.natDegree_add_le_of_degree_le
      · simp [Polynomial.natDegree_C]
      · exact Polynomial.natDegree_monomial_le _
    · simp [v]
  have h := D.polynomial_flow_independent S hS c hc (fun i => liftQ (b i)) hb v hv h₀ h₁
  convert h using 1
  funext i
  cases i <;> simp [v,FullPrimeBlocks.parabolic,Polynomial.coeff_C,Polynomial.coeff_monomial]

end
end BinomialPowerSums.PartialPrimeFlow.Operation
