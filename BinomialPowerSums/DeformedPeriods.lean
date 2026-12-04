import BinomialPowerSums.HarmonicPeriods
import BinomialPowerSums.BivariatePeriod

/-! # Fixed-chain mixed torus and cube periods for the deformed coefficients -/

namespace BinomialPowerSums.HarmonicPeriods

open MeasureTheory Finset Set Companions TorusSymbol
open scoped ComplexConjugate

noncomputable section

/-- All copies of a harmonic variable occurring in a polynomial monomial. -/
abbrev Block (e : (Bool × ℕ) →₀ ℕ) := (v : e.support) × Fin (e v.val)

/-- Every supported harmonic monomial of weighted degree `d` uses exactly
`d` interval coordinates in its product of cubes. -/
theorem block_dimension {P : MvPolynomial (Bool × ℕ) ℚ} {d : ℕ}
    (h : MvPolynomial.IsWeightedHomogeneous (fun v : Bool × ℕ ↦ v.2+1) P d)
    {e : (Bool × ℕ) →₀ ℕ} (he : e ∈ P.support) :
    (∑ i : Block e, (i.1.val.2+1)) = d := by
  have hd := h (MvPolynomial.mem_support_iff.mp he)
  rw [← hd,Finsupp.weight_apply,Finsupp.sum,Fintype.sum_sigma]
  change (∑ v : e.support, ∑ _ : Fin (e v.val), (v.val.2+1)) = _
  simp only [sum_const,card_univ,Fintype.card_fin]
  exact (Finset.sum_subtype e.support (fun _ ↦ Iff.rfl) (fun i ↦ e i • (i.2+1))).symm

/-- Product of the Lebesgue measures on the unit cubes specified by the
harmonic powers and their multiplicities. -/
def blockMeasure (e : (Bool × ℕ) →₀ ℕ) :
    Measure ((i : Block e) → Fin (i.1.val.2+1) → ℝ) :=
  Measure.pi fun i ↦ volume.restrict (cube (i.1.val.2+1))

instance blockMeasure_finite (e : (Bool × ℕ) →₀ ℕ) : IsFiniteMeasure (blockMeasure e) := by
  have (q : ℕ) : IsFiniteMeasure (volume.restrict (cube q)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc : IsCompact (cube q)).measure_lt_top⟩
  unfold blockMeasure
  infer_instance

/-- For a harmonic monomial, all cube factors are polynomials in their
integration variables and the same cube chain applies for every pair of entries. -/
def blockKernel (e : (Bool × ℕ) →₀ ℕ) (a b : ℕ)
    (z : (i : Block e) → Fin (i.1.val.2+1) → ℝ) : ℝ :=
  ∏ i, kernel (i.1.val.2+1) (if i.1.val.1 then b else a) (z i)

/-- Homogeneous component of the binomial kernel with one harmonic monomial. -/
def shell (e : (Bool × ℕ) →₀ ℕ) (n : ℕ) (A B : ℂ)
    (v : (i : Block e) → Fin (i.1.val.2+1) → ℝ) : ℂ :=
  ∑ k ∈ range (n+1), (n.choose k:ℂ)*A^(n-k)*B^k*(blockKernel e (n-k) k v:ℂ)

/-- The cube block gives exactly the monomial in harmonic numbers. -/
theorem integral_blockKernel (e : (Bool × ℕ) →₀ ℕ) (a b : ℕ) :
    (∫ z, blockKernel e a b z ∂blockMeasure e) =
      ∏ v ∈ e.support, (harmonicInput a b v:ℝ)^(e v) := by
  unfold blockKernel blockMeasure
  rw [integral_fintype_prod_eq_prod (ι := Block e) (μ := fun i ↦ volume.restrict (cube (i.1.val.2+1))) (f := fun (i : Block e) (x : Fin (i.1.val.2+1) → ℝ) ↦ kernel (i.1.val.2+1) (if i.1.val.1 then b else a) x)]
  simp only [integral_kernel]
  rw [Fintype.prod_sigma]
  change (∏ v : e.support, ∏ _ : Fin (e v.val), (harmonicInput a b v.val:ℝ)) = _
  simp only [prod_const,card_univ,Fintype.card_fin]
  exact (Finset.prod_subtype e.support (fun _ ↦ Iff.rfl) (fun i ↦ (harmonicInput a b i:ℝ)^(e i))).symm

/-- A mixed torus/cube period for one monomial of the universal harmonic
polynomial. The binomial coefficient left outside is from the final
two-variable geometric expansion. -/
def mixedIntegral (s : ℕ) (e : (Bool × ℕ) →₀ ℕ) (a b : ℕ) : ℂ :=
  ∫ z, (torusProduct z.1)^a * (starRingEnd ℂ (torusProduct z.1))^b *
      (blockKernel e a b z.2 : ℂ) ∂(torusHaar (Fin s)).prod (blockMeasure e)

theorem mixedIntegral_eq (s : ℕ) (e : (Bool × ℕ) →₀ ℕ) (a b : ℕ) :
    mixedIntegral s e a b =
      ((a+b).choose b:ℂ)^s * ∏ v ∈ e.support, (harmonicInput a b v:ℂ)^(e v) := by
  rw [mixedIntegral,integral_prod_mul (fun z : Fin s → UnitAddCircle ↦ torusProduct z^a*(starRingEnd ℂ (torusProduct z))^b)
    (fun z ↦ (blockKernel e a b z : ℂ)),integral_torusProduct_mixed,integral_complex_ofReal,
    integral_blockKernel]
  push_cast
  simp

/-- One weighted-homogeneous rational polynomial determines a fixed finite
collection of torus/cube chains for all bivariate coefficients of a chosen
deformation degree. This includes every ordinary and signed row on summing
along a total-degree diagonal. -/
theorem deformation_mixed_periods (s d : ℕ) :
    ∃ P : MvPolynomial (Bool × ℕ) ℚ,
      MvPolynomial.IsWeightedHomogeneous (fun v : Bool × ℕ ↦ v.2+1) P d ∧
      ∀ a b : ℕ, ((a+b).choose b:ℂ)^(s+1)*(deformationCoeff (s+1) a b d:ℂ) =
        ((a+b).choose b:ℂ) * ∑ e ∈ P.support, ((P.coeff e : ℚ):ℂ)*mixedIntegral s e a b := by
  obtain ⟨P,hP,h⟩ := exists_deformation_polynomial (s+1) d
  refine ⟨P,hP,fun a b ↦ ?_⟩
  have he := h a b
  change P.eval₂ (RingHom.id ℚ) (harmonicInput a b) = _ at he
  rw [MvPolynomial.eval₂_eq] at he
  have hc := congrArg (fun q : ℚ ↦ (q:ℂ)) he
  push_cast at hc
  rw [← hc]
  simp only [mixedIntegral_eq, id_eq, pow_succ, mul_sum]
  apply sum_congr rfl
  intro e _
  ring

end
end BinomialPowerSums.HarmonicPeriods
