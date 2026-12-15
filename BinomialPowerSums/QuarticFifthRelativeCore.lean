import BinomialPowerSums.DifferentialGaloisExtension

/-!
# Generic differential algebra for relative solution fields

Restricted derivations commute with solution-ring inclusions. Complete
fundamental solution algebras are stable under differential automorphisms,
and differential embeddings of intermediate fields extend to generated
fundamental solution fields. These facts do not depend on a chosen exponent.
-/

namespace BinomialPowerSums.DifferentialMatrix

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

/-- Restriction to a solution ring retains the ambient derivative after
coercion. Stating this generically keeps large concrete matrix proofs
opaque when comparing differential structures. -/
theorem solutionRing_derivative_coe
    {K S n : Type*} [Field K] [Field S] [Algebra K S]
    [Differential K] [Differential S] [DifferentialAlgebra K S]
    [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (Y : (Matrix n n S)ˣ)
    (hY : derivative Y.val = A.map (algebraMap K S)*Y.val) :
    letI := ringDifferential A Y hY
    ∀ x : solutionRing (K := K) Y, ((x′ : solutionRing (K := K) Y) : S) = (x : S)′ := by
  let := ringDifferential A Y hY
  intro x
  rfl

/-- An inclusion is differential when both derivatives are restrictions
of the same ambient derivative. The differential instances remain opaque. -/
theorem subalgebra_inclusion_differential
    {K S : Type*} [Field K] [Field S] [Algebra K S] [Differential S]
    (R T : Subalgebra K S) [Differential R] [Differential T]
    (hR : ∀ x : R, ((x′ : R) : S) = (x : S)′)
    (hT : ∀ x : T, ((x′ : T) : S) = (x : S)′)
    (h : R ≤ T) (x : R) :
    Subalgebra.inclusion h x′ = (Subalgebra.inclusion h x)′ := by
  apply Subtype.ext
  exact (hR x).trans (hT (Subalgebra.inclusion h x)).symm

end
end BinomialPowerSums.DifferentialMatrix

namespace BinomialPowerSums.DifferentialMatrix

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

theorem differential_solutionRing_map_eq
    {C K S n : Type*} [Field C] [Field K] [Field S]
    [Algebra C K] [Algebra K S] [Algebra C S] [IsScalarTower C K S]
    [Differential K] [Differential S] [DifferentialAlgebra K S]
    [Fintype n] [DecidableEq n]
    (hc : ∀ a : S, a′ = 0 → ∃ c : C, a = algebraMap C S c)
    (A : Matrix n n K) (Y : (Matrix n n S)ˣ)
    (hY : derivative Y.val = A.map (algebraMap K S)*Y.val)
    (σ : S ≃ₐ[K] S) (hσ : ∀ x, σ x′ = (σ x)′) :
    (solutionRing (K := K) Y).map σ.toAlgHom = solutionRing (K := K) Y := by
  let Z := mapUnit σ.toRingHom Y
  let M := Y⁻¹*Z
  have hZ : derivative Z.val = A.map (algebraMap K S)*Z.val := by
    rw [mapUnit_val,derivative_map σ.toRingHom (fun x => (hσ x).symm),hY]
    change σ.toRingHom.mapMatrix (_*_) = _
    rw [map_mul]
    congr 1
    ext i j
    exact σ.commutes (A i j)
  have hM : derivative M.val = 0 := transition_horizontal Y Z _ hY hZ
  have hm : ∀ i, ∃ a : K, coordinates M i = algebraMap K S a := by
    intro i
    obtain ⟨c,he⟩ := hc (coordinates M i) (coordinates_horizontal M hM i)
    exact ⟨algebraMap C K c,he.trans (IsScalarTower.algebraMap_apply C K S c)⟩
  have hZM : Z = Y*M := by dsimp [M]; group
  rw [image_solutionRing]
  change solutionRing (K := K) Z = solutionRing (K := K) Y
  rw [hZM,solutionRing_mul_eq Y M hm]

end
end BinomialPowerSums.DifferentialMatrix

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
