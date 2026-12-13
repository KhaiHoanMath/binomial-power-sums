import BinomialPowerSums.ParabolicPolynomial

/-! # Algebraic independence from a parabolic prime flow

The invariant velocities may be independent over a smaller coefficient ring
inside the silent arithmetic ring. No independence over the entire silent
ring is assumed.
-/
namespace BinomialPowerSums.FullPrimeBlocks
open PowerSeries PrimeJet ParabolicPolynomial
open scoped PowerSeries
noncomputable section

/-- A polynomial prime flow with independent leading velocities has independent
initial coordinates. -/
theorem polynomial_flow_independent {ι : Type*} (S : Subalgebra ℂ ℂ⟦X⟧)
    (hS : S≤baseRing) (c : S) (hc : c≠0) (b : ι→ℂ⟦X⟧)
    (hb : AlgebraicIndependent S b) (v : Option ι→Polynomial ℚ⟦X⟧)
    (hv : ∀ i, Flow (v i))
    (h₀ : Leading (Polynomial.map liftQ (v none)) 2 (algebraMap S ℂ⟦X⟧ c))
    (h₁ : ∀ i, Leading (Polynomial.map liftQ (v (some i))) 1 (b i)) :
    AlgebraicIndependent S (fun i=>liftQ ((v i).coeff 0)) := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hn
  let e : MvPolynomial (Option ι) S→+*Polynomial ℂ⟦X⟧ :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp S.val.toRingHom)
      (fun i=>Polynomial.map liftQ (v i))
  have he : Polynomial.constantCoeff.comp e =
      (MvPolynomial.aeval (R := S) (fun i=>liftQ ((v i).coeff 0))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [e]
    · intro i
      simp [e,Polynomial.constantCoeff]
  have hz : e P=0 := by
    apply relation_flow S hS v hv P
    change (Polynomial.constantCoeff.comp e) P=0
    rw [he]
    exact hP
  exact eval_ne_zero c hc b hb (fun i=>Polynomial.map liftQ (v i)) h₀ h₁ hn hz

/-- Unit acceleration in the first coordinate and constant independent
velocities in all other coordinates give algebraic independence. -/
theorem parabolic_independent {ι : Type*} (S : Subalgebra ℂ ℂ⟦X⟧)
    (hS : S≤baseRing) (x a : ℚ⟦X⟧) (y b : ι→ℚ⟦X⟧)
    (hx : First x a) (ha : First a 1)
    (hy : ∀ i, First (y i) (b i)) (hb₀ : ∀ i, First (b i) 0)
    (hb : AlgebraicIndependent S (fun i=>liftQ (b i))) :
    AlgebraicIndependent S (fun i : Option ι=>i.elim (liftQ x) (fun j=>liftQ (y j))) := by
  let c : S := algebraMap ℂ S (1/2)
  have hc : c≠0 := by
    apply (map_ne_zero (algebraMap ℂ S)).mpr
    norm_num
  let v : Option ι→Polynomial ℚ⟦X⟧ := fun i=>i.elim
    (parabolic x a (PowerSeries.C (1/2)))
    (fun j=>Polynomial.C (y j)+Polynomial.monomial 1 (b j))
  have hv : ∀ i, Flow (v i) := by
    rintro (_|i)
    · exact unit_parabolic_flow hx ha
    · exact linear_flow (hy i) (hb₀ i)
  have h₀ : Leading (Polynomial.map liftQ (v none)) 2 (algebraMap S ℂ⟦X⟧ c) := by
    constructor
    · apply Polynomial.natDegree_map_le.trans
      apply Polynomial.natDegree_add_le_of_degree_le
      · apply Polynomial.natDegree_add_le_of_degree_le
        · simp [Polynomial.natDegree_C]
        · exact (Polynomial.natDegree_monomial_le _).trans (by decide)
      · exact Polynomial.natDegree_monomial_le _
    · change (Polynomial.map liftQ (parabolic x a (PowerSeries.C (1/2)))).coeff 2=_
      simp only [Polynomial.coeff_map,parabolic,Polynomial.coeff_add,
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
  have ht := polynomial_flow_independent S hS c hc (fun i=>liftQ (b i)) hb v hv h₀ h₁
  convert ht using 1
  funext i
  cases i <;> simp [v,parabolic,Polynomial.coeff_C,Polynomial.coeff_monomial]

end
end BinomialPowerSums.FullPrimeBlocks
