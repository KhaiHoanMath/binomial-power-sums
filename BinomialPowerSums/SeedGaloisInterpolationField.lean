import BinomialPowerSums.SeedGaloisInterpolation

/-!
# Interpolation in generated differential fields

The inverse specialization at −t extends the action to the fraction
field. For a constant t, it commutes with differentiation on a set of
generators closed under differentiation, hence on the entire field.
-/

namespace BinomialPowerSums.SeedGalois.Interpolation

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false

variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {σ : F ≃ₐ[K] F} {s : Set F}

theorem fraction_of_generators (hs : IntermediateField.adjoin K s = ⊤) :
    IsFractionRing (Algebra.adjoin K s) F := by
  let : FaithfulSMul (Algebra.adjoin K s) F :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  apply IsFractionRing.of_field
  intro x
  have hx : x ∈ IntermediateField.adjoin K s := by rw [hs]; trivial
  obtain ⟨a,ha,b,hb,he⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,he⟩

variable [CharZero F] [Differential K] [Differential F] [DifferentialAlgebra K F]

theorem Affine.extend (h : Affine σ s) (hs : IntermediateField.adjoin K s = ⊤)
    (hd : ∀ x ∈ s, x′ ∈ s) (hσ : ∀ x : F, (σ x)′ = σ x′)
    (t : K) (ht : t′ = 0) :
    ∃ τ : F ≃ₐ[K] F, (∀ x : F, (τ x)′ = τ x′) ∧
      ∀ x ∈ s, τ x = x + algebraMap K F t * (σ x - x) := by
  let := fraction_of_generators hs
  let τ : F ≃ₐ[K] F := IsFractionRing.algEquivOfAlgEquiv (h.equivalence t)
  have he (x : F) (hx : x ∈ s) : τ x = x + algebraMap K F t * (σ x - x) := by
    let y : Algebra.adjoin K s := ⟨x,Algebra.subset_adjoin hx⟩
    exact (IsFractionRing.algEquivOfAlgEquiv_algebraMap (h.equivalence t) y).trans
      (h.shift_line t y (h.step _ hx))
  refine ⟨τ,?_,he⟩
  intro x
  have hx : x ∈ IntermediateField.adjoin K s := by rw [hs]; trivial
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rw [he x hx,he _ (hd x hx),map_add,Derivation.leibniz,map_sub,hσ,
      deriv_algebraMap,ht,map_zero,smul_zero,add_zero,smul_eq_mul]
  | algebraMap a => rw [τ.commutes,deriv_algebraMap,τ.commutes]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | mul x y _ _ hx hy =>
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,hx,hy]
  | inv x _ hx =>
    simp only [map_inv₀,Derivation.leibniz_inv,smul_eq_mul,map_mul,map_neg,map_pow,hx]

end
end BinomialPowerSums.SeedGalois.Interpolation
