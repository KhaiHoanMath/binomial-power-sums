import BinomialPowerSums.QuarticFifthRelativeSymplectic

/-!
# Relative action for every actual fifth-field embedding

The differential extension argument also applies to an arbitrary
differential embedding of an intermediate field. Therefore changing the
chosen comparison of the fifth solution field with the joint local field
does not change the full relative action fixing the quartic factor.
-/

namespace BinomialPowerSums.DifferentialMatrix

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 2000

variable {C K E S n : Type*} [Field C] [IsAlgClosed C] [Field K] [Field E] [Field S]
  [Algebra C K] [Algebra K E] [Algebra K S] [Algebra E S]
  [Algebra C S] [IsScalarTower C K S] [IsScalarTower K E S]
  [Differential K] [Differential E] [Differential S]
  [DifferentialAlgebra K S] [DifferentialAlgebra E S]
  [Fintype n] [DecidableEq n]

/-- An arbitrary differential embedding of an intermediate field into a
generated fundamental solution field extends to an automorphism of the
whole field. The image of the intermediate field need not be prescribed. -/
theorem exists_differential_embedding_extension
    (hc : ∀ a : S, a′ = 0 → ∃ c : C, a = algebraMap C S c)
    (hc0 : ∀ c : C, (algebraMap C S c)′ = 0)
    (A : Matrix n n K) (Y : (Matrix n n S)ˣ)
    (hY : derivative (Y : Matrix n n S) = A.map (algebraMap K S)*Y)
    [IsFractionRing (solutionRing (K := K) Y) S]
    (g : E →ₐ[K] S) (hg : ∀ x : E, g x′ = (g x)′) :
    ∃ τ : S ≃ₐ[K] S, (∀ x : S, τ x′ = (τ x)′) ∧
      ∀ x : E, τ (algebraMap E S x) = g x := by
  let i : E →+* S := algebraMap E S
  let A' : Matrix n n E := A.map (algebraMap K E)
  have hY' : derivative (Y : Matrix n n S) = A'.map i * Y := by
    rw [hY]
    congr 1
    ext a b
    exact IsScalarTower.algebraMap_apply K E S (A a b)
  let R := solutionRing (K := E) Y
  let R₀ := solutionRing (K := K) Y
  let := ringDifferential A' Y hY'
  let := ringDifferential A Y hY
  have := ringDifferentialAlgebra A' Y hY'
  have := ringDifferentialAlgebra A Y hY
  have : DifferentialAlgebra R₀ S := ⟨fun _ => rfl⟩
  have hle : R₀ ≤ R.restrictScalars K := by
    apply Algebra.adjoin_le_iff.mpr
    rintro _ ⟨a,rfl⟩
    exact coordinate_mem_solutionRing Y a
  let j : R₀ →ₐ[K] R := Subalgebra.inclusion hle
  have hjd (a : R₀) : j a′ = (j a)′ := by apply Subtype.ext; rfl
  have hZ := ringMatrix_equation A' Y hY'
  have hgen := ringMatrix_generates (K := E) Y
  let Z := ringMatrix (K := E) Y
  have hYg : derivative (Y : Matrix n n S) = A'.map g * Y := by
    rw [hY]
    congr 1
    ext a b
    exact (g.commutes (A a b)).symm
  have hψ : ∃ ψ : R →ₐ[K] S, (∀ a : R, ψ a′ = (ψ a)′) ∧
      ∀ x : E, ψ (algebraMap E R x) = g x := by
    let : Algebra E S := g.toRingHom.toAlgebra
    have : DifferentialAlgebra E S := ⟨fun x => (hg x).symm⟩
    have : IsScalarTower K E S :=
      IsScalarTower.of_algebraMap_eq (fun a => (g.commutes a).symm)
    obtain ⟨ψ,hdψ,_⟩ := exists_differential_comparison hc hc0 A' Y Z hYg hZ hgen
    refine ⟨ψ.restrictScalars K,hdψ,?_⟩
    intro x
    exact ψ.commutes x
  obtain ⟨ψ,hdψ,hψE⟩ := hψ
  let ψ₀ : R₀ →ₐ[K] S := ψ.comp j
  have hdψ₀ (a : R₀) : ψ₀ a′ = (ψ₀ a)′ := by
    change ψ (j a′) = (ψ (j a))′
    rw [hjd,hdψ]
  obtain ⟨e,he,hde⟩ := differential_map_solutionRing_automorphism hc A Y hY ψ₀ hdψ₀
  let τ : S ≃ₐ[K] S := IsFractionRing.algEquivOfAlgEquiv e
  have hτ (a : R₀) : τ (a : S) = ψ (j a) :=
    (IsFractionRing.algEquivOfAlgEquiv_algebraMap e a).trans (he a)
  have hτR (x : R) : τ (x : S) = ψ x := by
    obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective R₀ (x : S)
    have hb0 : (b : S) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    have hx : x * j b = j a := by
      apply Subtype.ext
      change (x : S)*(b : S) = a
      rw [← hab]
      exact div_mul_cancel₀ _ hb0
    have heq := congrArg ψ hx
    rw [map_mul,← hτ,← hτ] at heq
    have hbτ : τ (b : S) ≠ 0 := by
      intro h
      apply hb0
      exact τ.injective (h.trans (map_zero τ).symm)
    apply mul_right_cancel₀ hbτ
    rw [← map_mul,heq]
    exact congrArg τ (congrArg Subtype.val hx)
  refine ⟨τ,fun x => fraction_automorphism_differential e hde x,?_⟩
  intro x
  exact (hτR (algebraMap E R x)).trans (hψE x)

end
end BinomialPowerSums.DifferentialMatrix

namespace BinomialPowerSums.QuarticFifthRelative

open RelativePeriodAlgebra FifthComplex DifferentialMatrix
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter rationalAlgebra parameter rationalDifferentialAlgebra
attribute [local instance] QuarticFifthJoint.Conifold.ringDifferential
attribute [local instance] DifferentialFraction.differential
attribute [local instance] ringAlgebra baseAlgebra ringTower ringDifferentialAlgebra
attribute [local instance] differentialAlgebra constantAlgebra constantTower
attribute [local instance] fifthAlgebra fifthTower fifthDifferentialAlgebra fundamentalUnit_generates
attribute [local instance] FifthSolutionField.baseAlgebra FifthSolutionField.differential
attribute [local instance] FifthSolutionField.differentialAlgebra
set_option backward.isDefEq.respectTransparency false

/-- Every actual differential embedding of the fifth field into the joint
field is conjugate to the compatible conifold embedding. -/
theorem embedding_conjugate (f : FifthSolutionField.Extension →ₐ[K] Extension)
    (hf : ∀ x, f x′ = (f x)′) :
    ∃ ν : Extension ≃ₐ[K] Extension, IsDifferential ν ∧
      ∀ x, ν (fifthEmbedding x) = f x := by
  exact exists_differential_embedding_extension constants constant_derivative
    QuarticFifthJoint.systemMatrix fundamentalUnit fundamentalUnit_equation f hf

/-- The full supported fifth action is independent of the chosen actual
differential embedding into the joint field. -/
theorem exists_supported_extension_of_embedding
    (f : FifthSolutionField.Extension →ₐ[K] Extension)
    (hf : ∀ x, f x′ = (f x)′) (σ : FifthSolutionField.Automorphism) :
    ∃ τ : Extension ≃ₐ[K] Extension, IsDifferential τ ∧
      (∀ x ∈ quarticField, τ x = x) ∧ ∀ x, τ (f x) = f (σ.val x) := by
  obtain ⟨ν,hν,heν⟩ := embedding_conjugate f hf
  obtain ⟨υ,hυ,hqυ,heυ⟩ := every_fifth_supported σ
  let τ := ν*υ*ν⁻¹
  have hτ : IsDifferential τ :=
    differential_mul (differential_mul hν hυ) (differential_inv hν)
  have hqτ : FixesQuartic τ := by
    intro x hx
    change ν (υ (ν.symm x)) = x
    rw [hqυ _ (quartic_stable ν⁻¹ (differential_inv hν) x hx),ν.apply_symm_apply]
  refine ⟨τ,hτ,fun x hx => fixesQuartic_field hqτ x hx,?_⟩
  intro x
  change ν (υ (ν.symm (f x))) = f (σ.val x)
  rw [← heν x,ν.symm_apply_apply,heυ,heν]

end
end BinomialPowerSums.QuarticFifthRelative
