import BinomialPowerSums.DifferentialSolutionRingAutomorphism

/-!
# Extending automorphisms inside a fundamental solution field

Every differential automorphism of an intermediate differential field
extends to the whole generated fundamental solution field, provided the
constant field is algebraically closed and no new constants occur.

The intermediate field is not assumed to be a solution field. We twist
its action on the target, apply constant specialization to its generated
solution ring, and then use normality of the original solution ring.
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

/-- An intermediate differential-field automorphism extends to the
actual fraction field of a fundamental solution ring. -/
theorem exists_differential_automorphism_extension
    (hc : ∀ a : S, a′ = 0 → ∃ c : C, a = algebraMap C S c)
    (hc0 : ∀ c : C, (algebraMap C S c)′ = 0)
    (A : Matrix n n K) (Y : (Matrix n n S)ˣ)
    (hY : derivative (Y : Matrix n n S) =
      A.map (algebraMap K S)*(Y : Matrix n n S))
    [IsFractionRing (solutionRing (K := K) Y) S]
    (σ : E ≃ₐ[K] E) (hσ : ∀ x : E, σ x′ = (σ x)′) :
    ∃ τ : S ≃ₐ[K] S, (∀ x : S, τ x′ = (τ x)′) ∧
      ∀ x : E, τ (algebraMap E S x) = algebraMap E S (σ x) := by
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
  have hjd (a : R₀) : j a′ = (j a)′ := rfl
  have hZ := ringMatrix_equation A' Y hY'
  have hgen := ringMatrix_generates (K := E) Y
  let Z := ringMatrix (K := E) Y
  let g : E →+* S := i.comp σ.toRingHom
  have hgK (a : K) : g (algebraMap K E a) = algebraMap K S a := by
    change i (σ (algebraMap K E a)) = _
    rw [σ.commutes]
    exact (IsScalarTower.algebraMap_apply K E S a).symm
  have hgd (x : E) : (g x)′ = g x′ := by
    change (algebraMap E S (σ x))′ = algebraMap E S (σ x′)
    rw [deriv_algebraMap,hσ]
  have hYg : derivative (Y : Matrix n n S) = A'.map g * Y := by
    rw [hY]
    congr 1
    ext a b
    exact (hgK (A a b)).symm
  have hψ : ∃ ψ : R →ₐ[K] S, (∀ a : R, ψ a′ = (ψ a)′) ∧
      ∀ x : E, ψ (algebraMap E R x) = i (σ x) := by
    let : Algebra E S := g.toAlgebra
    have : DifferentialAlgebra E S := ⟨hgd⟩
    have : IsScalarTower K E S :=
      IsScalarTower.of_algebraMap_eq (fun a => (hgK a).symm)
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
