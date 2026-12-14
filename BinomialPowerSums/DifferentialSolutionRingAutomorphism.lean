import BinomialPowerSums.DifferentialSolutionRingComparison
import BinomialPowerSums.DifferentialFractionComparison

/-!
# Differential maps of a solution ring are automorphisms

A differential map from a generated fundamental solution ring back
into its ambient field has exactly the original solution ring as its
image. The constant transition matrix gives surjectivity; Noetherianity
then gives injectivity. The resulting ring automorphism extends to any
specified fraction field.
-/

namespace BinomialPowerSums.DifferentialMatrix

open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra

variable {C K S n : Type*} [Field C] [Field K] [Field S]
  [Algebra C K] [Algebra K S] [Algebra C S] [IsScalarTower C K S]
  [Differential K] [Differential S] [DifferentialAlgebra K S]
  [Fintype n] [DecidableEq n]

/-- Every differential map into the ambient field restricts to an
automorphism of the actual generated solution ring. -/
theorem differential_map_solutionRing_automorphism
    (hc : ∀ a : S, a′ = 0 → ∃ c : C, a = algebraMap C S c)
    (A : Matrix n n K) (Y : (Matrix n n S)ˣ)
    (hY : derivative (Y : Matrix n n S) =
      A.map (algebraMap K S)*(Y : Matrix n n S))
    (ψ : solutionRing (K := K) Y →ₐ[K] S) :
    letI := ringDifferential A Y hY
    (∀ a, ψ a′ = (ψ a)′) →
    ∃ e : solutionRing (K := K) Y ≃ₐ[K] solutionRing (K := K) Y,
      (∀ a, (e a : S) = ψ a) ∧ (∀ a, e a′ = (e a)′) := by
  let := ringDifferential A Y hY
  have := solutionRing_noetherian (K := K) Y
  intro hdψ
  let Z := mapUnit ψ.toRingHom (ringMatrix (K := K) Y)
  have hZ : derivative (Z : Matrix n n S) = A.map (algebraMap K S)*Z := by
    rw [mapUnit_val,derivative_map ψ.toRingHom (fun a => (hdψ a).symm),
      ringMatrix_equation A Y hY]
    change ψ.toRingHom.mapMatrix (_ * _) = _
    rw [map_mul]
    congr 1
    ext i j
    exact ψ.commutes (A i j)
  let M := Y⁻¹*Z
  have hM : derivative (M : Matrix n n S) = 0 :=
    transition_horizontal Y Z _ hY hZ
  have hm : ∀ i, ∃ a : K, coordinates M i = algebraMap K S a := by
    intro i
    obtain ⟨c,hc⟩ := hc (coordinates M i) (coordinates_horizontal M hM i)
    exact ⟨algebraMap C K c,hc.trans (IsScalarTower.algebraMap_apply C K S c)⟩
  have hZM : Z = Y*M := by dsimp [M]; group
  have hrange : ψ.range = solutionRing (K := K) Y := by
    calc
      ψ.range = (⊤ : Subalgebra K (solutionRing (K := K) Y)).map ψ :=
        (Algebra.map_top ψ).symm
      _ = (solutionRing (K := K) (ringMatrix (K := K) Y)).map ψ := by
        change (⊤ : Subalgebra K (solutionRing (K := K) Y)).map ψ =
          (Algebra.adjoin K (Set.range (coordinates (ringMatrix (K := K) Y)))).map ψ
        rw [ringMatrix_generates]
      _ = solutionRing (K := K) Z := image_solutionRing ψ (ringMatrix (K := K) Y)
      _ = solutionRing (K := K) Y := by rw [hZM,solutionRing_mul_eq Y M hm]
  let f := ψ.codRestrict (solutionRing (K := K) Y)
    (fun a => hrange.le (ψ.mem_range_self a))
  have hf : Function.Surjective f := by
    intro y
    have hy : (y : S) ∈ ψ.range := hrange.ge y.property
    obtain ⟨a,ha⟩ := hy
    exact ⟨a,Subtype.ext ha⟩
  have hi := NoetherianRing.injective_of_surjective f.toRingHom hf
  refine ⟨AlgEquiv.ofBijective f ⟨hi,hf⟩,fun _ => rfl,?_⟩
  intro a
  exact Subtype.ext (hdψ a)

omit [Differential K] in
/-- Fraction-field extension of a differential automorphism of a domain
is differential for every compatible fraction-field model. -/
theorem fraction_automorphism_differential
    {R F : Type*} [CommRing R] [IsDomain R] [Field F]
    [Algebra K R] [Algebra K F] [Algebra R F] [IsScalarTower K R F]
    [IsFractionRing R F] [Differential R] [Differential F] [DifferentialAlgebra R F]
    (e : R ≃ₐ[K] R) (he : ∀ a, e a′ = (e a)′) (x : F) :
    (IsFractionRing.algEquivOfAlgEquiv e : F ≃ₐ[K] F) x′ =
      ((IsFractionRing.algEquivOfAlgEquiv e : F ≃ₐ[K] F) x)′ := by
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R x
  simp only [Derivation.leibniz_div,smul_eq_mul,deriv_algebraMap,map_div₀,
    map_mul,map_sub,map_inv₀,map_pow,IsFractionRing.algEquivOfAlgEquiv_algebraMap,he]

end
end BinomialPowerSums.DifferentialMatrix
