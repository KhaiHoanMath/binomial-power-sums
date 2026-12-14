import BinomialPowerSums.PolynomialTranslationSpace
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.Derivation.DifferentialRing

/-!
# Actual automorphisms of a rationally generated differential field

Every base-field translation of an algebraically independent field-generating
tuple defines an automorphism of the actual field. A map of fields is
differential once this is checked on the coefficient field and the field
generators. The latter criterion includes inversion, so it applies to the
whole generated field rather than just the polynomial algebra.
-/

namespace BinomialPowerSums.PolynomialTranslation

open MvPolynomial
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]

/-- Polynomial translation is invertible, with inverse the opposite translation. -/
def shiftEquiv (v : ι → K) : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
  AlgEquiv.ofAlgHom (shift v) (shift (-v))
    (by ext i; simp [shift]) (by ext i; simp [shift])

@[simp] theorem shiftEquiv_X (v : ι → K) (i : ι) :
    shiftEquiv v (X i) = X i+C (v i) := by
  change shift v (X i) = _
  simp [shift]

/-- A rational presentation of the actual field by its independent generators. -/
def generatedRationalEquiv (x : ι → L) (hx : AlgebraicIndependent K x)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤) :
    FractionRing (MvPolynomial ι K) ≃ₐ[K] L :=
  (hx.aevalEquivField.trans (IntermediateField.equivOfEq hgen)).trans
    IntermediateField.topEquiv

@[simp] theorem generatedRationalEquiv_polynomial (x : ι → L)
    (hx : AlgebraicIndependent K x)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (P : MvPolynomial ι K) :
    generatedRationalEquiv x hx hgen (algebraMap _ _ P) = aeval x P :=
  hx.aevalEquivField_algebraMap_apply_coe P

/-- Translation of the actual independent generators, transported through
their rational-function-field presentation. -/
def generatedTranslation (x : ι → L) (hx : AlgebraicIndependent K x)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤) (v : ι → K) :
    L ≃ₐ[K] L :=
  ((generatedRationalEquiv x hx hgen).symm.trans
    (IsFractionRing.algEquivOfAlgEquiv (shiftEquiv v))).trans
      (generatedRationalEquiv x hx hgen)

/-- The constructed automorphism realizes every prescribed base-field translation. -/
@[simp] theorem generatedTranslation_generator (x : ι → L)
    (hx : AlgebraicIndependent K x)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (v : ι → K) (i : ι) :
    generatedTranslation x hx hgen v (x i) = x i+algebraMap K L (v i) := by
  have hi : generatedRationalEquiv x hx hgen
      (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)) (X i)) = x i := by
    rw [generatedRationalEquiv_polynomial,aeval_X]
  rw [← hi]
  change generatedRationalEquiv x hx hgen
    (IsFractionRing.algEquivOfAlgEquiv (shiftEquiv v)
      ((generatedRationalEquiv x hx hgen).symm
        (generatedRationalEquiv x hx hgen _))) = _
  rw [AlgEquiv.symm_apply_apply,IsFractionRing.algEquivOfAlgEquiv_algebraMap,
    shiftEquiv_X,generatedRationalEquiv_polynomial,map_add,aeval_X,aeval_C,hi]

/-- Field-generation detects equality of ring maps agreeing on the coefficient field. -/
theorem ringHom_ext_of_generated {S : Type*} [Semiring S]
    (x : ι → L) (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    {σ τ : L →+* S} (hbase : ∀ a : K, σ (algebraMap K L a) = τ (algebraMap K L a))
    (h : ∀ i, σ (x i) = τ (x i)) : σ = τ := by
  ext z
  have hz : z ∈ IntermediateField.adjoin K (Set.range x) := by rw [hgen]; trivial
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz => obtain ⟨i,rfl⟩ := hz; exact h i
  | algebraMap a => exact hbase a
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
  | mul a b _ _ ha hb => rw [map_mul,map_mul,ha,hb]
  | inv a _ ha => exact eq_on_inv₀ _ _ ha

/-- Field-generation detects equality of algebra maps on the actual ambient field. -/
theorem algHom_ext_of_generated {S : Type*} [Semiring S] [Algebra K S]
    (x : ι → L) (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    {σ τ : L →ₐ[K] S} (h : ∀ i, σ (x i) = τ (x i)) : σ = τ := by
  ext z
  have hz : z ∈ IntermediateField.adjoin K (Set.range x) := by rw [hgen]; trivial
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz => obtain ⟨i,rfl⟩ := hz; exact h i
  | algebraMap a => rw [σ.commutes,τ.commutes]
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
  | mul a b _ _ ha hb => rw [map_mul,map_mul,ha,hb]
  | inv a _ ha => exact eq_on_inv₀ _ _ ha

section Differential

variable [Differential K] [Differential L] [DifferentialAlgebra K L]

/-- A coefficient-field automorphism is differential if it commutes with
the derivation on a field-generating family. -/
theorem differential_of_generated (x : ι → L)
    (hgen : IntermediateField.adjoin K (Set.range x) = ⊤)
    (σ : L ≃ₐ[K] L) (h : ∀ i, (σ (x i))′ = σ (x i)′) :
    ∀ z : L, (σ z)′ = σ z′ := by
  intro z
  have hz : z ∈ IntermediateField.adjoin K (Set.range x) := by rw [hgen]; trivial
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz => obtain ⟨i,rfl⟩ := hz; exact h i
  | algebraMap a => simp only [σ.commutes,deriv_algebraMap]
  | add a b _ _ ha hb =>
    rw [map_add,Derivation.map_add (Differential.deriv : Derivation ℤ L L),ha,hb,
      Derivation.map_add (Differential.deriv : Derivation ℤ L L),map_add]
  | mul a b _ _ ha hb =>
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,ha,hb,map_add]
  | inv a _ ha =>
    simp only [map_inv₀,Derivation.leibniz_inv,smul_eq_mul,map_neg,map_pow,map_mul,ha]

end Differential
end
end BinomialPowerSums.PolynomialTranslation
