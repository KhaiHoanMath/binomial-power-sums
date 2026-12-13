import BinomialPowerSums.PartialPrimeFlow

/-! # Parabolic curves of a partial prime operation

A first coordinate with constant acceleration and independent invariant
velocities in the other coordinates cannot satisfy a polynomial relation
over the silent coefficient subalgebra. The operation is an actual partial
derivation graph; no global derivation on all power series is required.
-/

namespace BinomialPowerSums.PartialPrimeFlow.Operation
open PowerSeries PrimeJet ParabolicPolynomial
open scoped PowerSeries
noncomputable section
variable (D : PartialPrimeFlow.Operation)

/-- A quadratic integral curve with acceleration twice its top coefficient. -/
theorem parabolic_flow {x a c : ℚ⟦X⟧} (hx : D.graph x a)
    (ha : D.graph a (2*c)) (hc : D.graph c 0) :
    D.Flow (FullPrimeBlocks.parabolic x a c) := by
  intro n
  rw [Polynomial.coeff_derivative]
  rcases n with _ | _ | _ | n
  · simpa [FullPrimeBlocks.parabolic,Polynomial.coeff_monomial] using hx
  · convert ha using 1 <;> simp [FullPrimeBlocks.parabolic,Polynomial.coeff_monomial]; ring
  · simpa [FullPrimeBlocks.parabolic,Polynomial.coeff_monomial] using hc
  · simpa [FullPrimeBlocks.parabolic,Polynomial.coeff_monomial] using D.zero

/-- Independent leading velocities prevent cancellation in polynomial flows. -/
theorem polynomial_flow_independent {ι : Type*} (S : Subalgebra ℂ ℂ⟦X⟧)
    (hS : D.Silent S) (c : S) (hc : c≠0) (b : ι → ℂ⟦X⟧)
    (hb : AlgebraicIndependent S b) (v : Option ι → Polynomial ℚ⟦X⟧)
    (hv : ∀ i, D.Flow (v i))
    (h₀ : Leading (Polynomial.map liftQ (v none)) 2 (algebraMap S ℂ⟦X⟧ c))
    (h₁ : ∀ i, Leading (Polynomial.map liftQ (v (some i))) 1 (b i)) :
    AlgebraicIndependent S (fun i => liftQ ((v i).coeff 0)) := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hn
  let e : MvPolynomial (Option ι) S →+* Polynomial ℂ⟦X⟧ :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp S.val.toRingHom)
      (fun i => Polynomial.map liftQ (v i))
  have he : Polynomial.constantCoeff.comp e =
      (MvPolynomial.aeval (R := S) (fun i => liftQ ((v i).coeff 0))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [e]
    · intro i
      simp [e,Polynomial.constantCoeff]
  have hz : e P=0 := by
    apply relation_flow D S hS v hv P
    change (Polynomial.constantCoeff.comp e) P=0
    rw [he]
    exact hP
  exact eval_ne_zero c hc b hb (fun i => Polynomial.map liftQ (v i)) h₀ h₁ hn hz

/-- Acceleration two in one coordinate and independent constant velocities
in every other coordinate imply algebraic independence. This includes
arbitrary infinite index types. -/
theorem parabolic_independent {ι : Type*} (S : Subalgebra ℂ ℂ⟦X⟧)
    (hS : D.Silent S) (x a : ℚ⟦X⟧) (y b : ι → ℚ⟦X⟧)
    (hx : D.graph x a) (ha : D.graph a 2) (h₁ : D.graph 1 0)
    (hy : ∀ i, D.graph (y i) (b i)) (hb₀ : ∀ i, D.graph (b i) 0)
    (hb : AlgebraicIndependent S (fun i => liftQ (b i))) :
    AlgebraicIndependent S
      (fun i : Option ι => i.elim (liftQ x) (fun j => liftQ (y j))) := by
  let v : Option ι → Polynomial ℚ⟦X⟧ := fun i => i.elim
    (FullPrimeBlocks.parabolic x a 1)
    (fun j => Polynomial.C (y j)+Polynomial.monomial 1 (b j))
  have hv : ∀ i, D.Flow (v i) := by
    rintro (_|i)
    · exact D.parabolic_flow hx (by simpa only [mul_one] using ha) h₁
    · exact D.linear_flow (hy i) (hb₀ i)
  have h₀ : Leading (Polynomial.map liftQ (v none)) 2 (algebraMap S ℂ⟦X⟧ 1) := by
    constructor
    · apply Polynomial.natDegree_map_le.trans
      apply Polynomial.natDegree_add_le_of_degree_le
      · apply Polynomial.natDegree_add_le_of_degree_le
        · simp [Polynomial.natDegree_C]
        · exact (Polynomial.natDegree_monomial_le _).trans (by decide)
      · exact Polynomial.natDegree_monomial_le _
    · simp [v,FullPrimeBlocks.parabolic,Polynomial.coeff_monomial]
  have ht (i : ι) : Leading (Polynomial.map liftQ (v (some i))) 1 (liftQ (b i)) := by
    constructor
    · apply Polynomial.natDegree_map_le.trans
      apply Polynomial.natDegree_add_le_of_degree_le
      · simp [Polynomial.natDegree_C]
      · exact Polynomial.natDegree_monomial_le _
    · simp [v]
  have hi := D.polynomial_flow_independent S hS 1 one_ne_zero
    (fun i => liftQ (b i)) hb v hv h₀ ht
  convert hi using 1
  funext i
  cases i <;> simp [v,FullPrimeBlocks.parabolic,Polynomial.coeff_C,Polynomial.coeff_monomial]

end
end BinomialPowerSums.PartialPrimeFlow.Operation
