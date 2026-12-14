import BinomialPowerSums.PolynomialTranslationSpace
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.Derivation.Basic

/-!
# Actual automorphisms from independent rational coordinates

An independent tuple that generates an extension as a field admits
every translation by a tuple from the base field. This constructs
automorphisms of the actual extension, not just maps of polynomial
relations. Commutation with a derivation can then be checked on the
base field and the generators.
-/

namespace BinomialPowerSums.PolynomialTranslation

open MvPolynomial
noncomputable section

variable {K L ι : Type} [Field K] [Field L] [Algebra K L]

/-- Polynomial coordinate translation and its inverse. -/
def shiftEquiv (v : ι → K) : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
  AlgEquiv.ofAlgHom (shift v) (shift (-v))
    (by ext i; simp [shift]) (by ext i; simp [shift])

@[simp] theorem shiftEquiv_X (v : ι → K) (i : ι) :
    shiftEquiv v (X i) = X i+C (v i) := by
  change shift v (X i) = _
  simp [shift]

local instance : Algebra K (FractionRing (MvPolynomial ι K)) :=
  OreLocalization.instAlgebra (R₀ := K) (R := MvPolynomial ι K)

/-- Every base-field translation of independent field generators is
realized by an automorphism of their entire actual field. -/
theorem exists_translation_automorphism (u : ι → L)
    (hu : AlgebraicIndependent K u)
    (hgen : IntermediateField.adjoin K (Set.range u) = ⊤) (v : ι → K) :
    ∃ σ : L ≃ₐ[K] L, ∀ i, σ (u i) = u i+algebraMap K L (v i) := by
  let P := MvPolynomial ι K
  let F := FractionRing P
  let e : F ≃ₐ[K] L :=
    (hu.aevalEquivField.trans (IntermediateField.equivOfEq hgen)).trans
      IntermediateField.topEquiv
  have he (i : ι) : e (algebraMap P F (X i)) = u i := by
    change (hu.aevalEquivField (algebraMap P F (X i)) : L) = u i
    simpa only [MvPolynomial.aeval_X] using
      hu.aevalEquivField_algebraMap_apply_coe (X i)
  let t : F ≃ₐ[K] F := IsFractionRing.algEquivOfAlgEquiv (shiftEquiv v)
  let σ : L ≃ₐ[K] L := e.symm.trans (t.trans e)
  refine ⟨σ,fun i => ?_⟩
  rw [← he i]
  change e (t (e.symm (e (algebraMap P F (X i))))) = _
  rw [e.symm_apply_apply]
  change e (IsFractionRing.algEquivOfAlgEquiv (shiftEquiv v)
    (algebraMap P F (X i))) = _
  rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap,shiftEquiv_X,map_add,map_add,he]
  congr 1
  exact e.commutes (v i)

/-- Two compatible actions commute with the derivation throughout a
generated field as soon as they commute on its specified generators. -/
theorem differential_of_generators (D : Derivation ℤ L L)
    (hK : ∀ a : K, ∃ b : K, D (algebraMap K L a) = algebraMap K L b) (u : ι → L)
    (hgen : IntermediateField.adjoin K (Set.range u) = ⊤)
    (σ : L ≃ₐ[K] L) (hσ : ∀ i, D (σ (u i)) = σ (D (u i))) :
    ∀ x : L, D (σ x) = σ (D x) := by
  intro x
  have hx : x ∈ IntermediateField.adjoin K (Set.range u) := by rw [hgen]; trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hσ i
  | algebraMap a =>
    obtain ⟨b,hb⟩ := hK a
    rw [σ.commutes,hb,σ.commutes]
  | add x y _ _ hx hy => simp only [map_add,hx,hy]
  | mul x y _ _ hx hy =>
    simp only [map_mul,D.leibniz,smul_eq_mul,map_add,hx,hy]
  | inv x _ hx =>
    simp only [map_inv₀,D.leibniz_inv,smul_eq_mul,map_mul,map_neg,map_pow,hx]

end
end BinomialPowerSums.PolynomialTranslation
