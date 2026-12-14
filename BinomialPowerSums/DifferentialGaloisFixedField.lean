import BinomialPowerSums.DifferentialConstantSeparation
import BinomialPowerSums.DifferentialSolutionRingAutomorphism
import BinomialPowerSums.TensorNilpotentDescent

/-!
# The fixed field of a generated differential solution field

The field of fractions of a fundamental solution ring, with no new
constants and algebraically closed constant field, has fixed field
exactly the original parameter field. The proof separates tensor
elements by differential constant specializations, and handles possible
nilpotents using characteristic-zero tensor descent.
-/

namespace BinomialPowerSums.DifferentialMatrix

open scoped Differential TensorProduct
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] DifferentialTensorProduct.differential
attribute [local instance] DifferentialTensorProduct.left_differentialAlgebra
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 2000

private theorem mapped_system {K R T n : Type*} [Field K]
    [CommRing R] [CommRing T] [Algebra K R] [Algebra K T]
    [Differential R] [Differential T] [Fintype n] [DecidableEq n]
    (f : R →ₐ[K] T) (hf : ∀ a : R, (f a)′ = f a′)
    (A : Matrix n n K) (Y : Matrix n n R)
    (hY : derivative Y = A.map (algebraMap K R)*Y) :
    derivative (Y.map f) = A.map (algebraMap K T)*Y.map f := by
  have hd : derivative (Y.map f) = (derivative Y).map f := by
    ext i j
    exact hf (Y i j)
  rw [hd,hY]
  change f.toRingHom.mapMatrix ((algebraMap K R).mapMatrix A*Y) = _
  rw [map_mul]
  congr 1
  ext i j
  exact f.commutes (A i j)

variable {C K S n : Type*} [Field C] [IsAlgClosed C] [Field K] [CharZero K] [Field S]
  [Algebra C K] [Algebra K S] [Algebra C S] [IsScalarTower C K S]
  [Differential K] [Differential S] [DifferentialAlgebra K S]
  [Fintype n] [DecidableEq n]

/-- An element fixed by every differential automorphism of the actual
fraction field of a fundamental system belongs to the base field. -/
theorem fixed_element_mem_base
    (hc : ∀ a : S, a′ = 0 → ∃ c : C, a = algebraMap C S c)
    (hc0 : ∀ c : C, (algebraMap C S c)′ = 0)
    (A : Matrix n n K) (Y : (Matrix n n S)ˣ)
    (hY : derivative (Y : Matrix n n S) =
      A.map (algebraMap K S)*(Y : Matrix n n S))
    [IsFractionRing (solutionRing (K := K) Y) S]
    (x : S)
    (hx : ∀ σ : S ≃ₐ[K] S, (∀ a : S, (σ a)′ = σ a′) → σ x = x) :
    ∃ a : K, algebraMap K S a = x := by
  let R := solutionRing (K := K) Y
  let := ringDifferential A Y hY
  have := ringDifferentialAlgebra A Y hY
  have : DifferentialAlgebra R S := ⟨fun _ => rfl⟩
  let l : S →ₐ[K] S ⊗[K] R := Algebra.TensorProduct.includeLeft
  let r : R →ₐ[K] S ⊗[K] R := Algebra.TensorProduct.includeRight
  let Yl := mapUnit l.toRingHom Y
  let Yr := mapUnit r.toRingHom (ringMatrix (K := K) Y)
  let Z := Yl⁻¹*Yr
  have hl (s : S) : (l s)′ = l s′ := deriv_algebraMap s
  have hr (a : R) : (r a)′ = r a′ := DifferentialTensorProduct.derivative_includeRight a
  have hYl : derivative (Yl : Matrix n n (S ⊗[K] R)) =
      A.map (algebraMap K (S ⊗[K] R))*Yl :=
    mapped_system l hl A _ hY
  have hYr : derivative (Yr : Matrix n n (S ⊗[K] R)) =
      A.map (algebraMap K (S ⊗[K] R))*Yr :=
    mapped_system r hr A _ (ringMatrix_equation A Y hY)
  have hZ : derivative (Z : Matrix n n (S ⊗[K] R)) = 0 :=
    transition_horizontal Yl Yr _ hYl hYr
  have hgen : Function.Surjective (MvPolynomial.aeval (R := S) (coordinates Z)) := by
    intro t
    have ht : t ∈ (MvPolynomial.aeval (R := S) (coordinates Z)).range := by
      rw [MvPolynomial.aeval_range,tensor_generated_by_transition Y
        (ringMatrix (K := K) Y) (ringMatrix_generates Y)]
      trivial
    exact ht
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective R x
  have hb0 : (b : S) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hxb : x*(b : S) = a := by rw [← hab]; exact div_mul_cancel₀ _ hb0
  let w : S ⊗[K] R := x ⊗ₜ[K] b-(1 : S) ⊗ₜ[K] a
  have hw : IsNilpotent w := by
    by_contra hw
    obtain ⟨φ,hdφ,hφw⟩ := DifferentialConstants.exists_constant_specialization_ne_zero
      hc hc0 (coordinates Z) (coordinates_horizontal Z hZ) hgen w hw
    let ψ : R →ₐ[K] S := (φ.restrictScalars K).comp r
    have hdψ (a : R) : ψ a′ = (ψ a)′ := by
      change φ (r a′) = (φ (r a))′
      rw [← hr,hdφ]
    obtain ⟨e,he,hde⟩ := differential_map_solutionRing_automorphism hc A Y hY ψ hdψ
    let σ : S ≃ₐ[K] S := IsFractionRing.algEquivOfAlgEquiv e
    have hdσ (s : S) : (σ s)′ = σ s′ :=
      (fraction_automorphism_differential e hde s).symm
    have hσ (a : R) : σ (a : S) = ψ a :=
      (IsFractionRing.algEquivOfAlgEquiv_algebraMap e a).trans (he a)
    have hφ (s : S) (a : R) : φ (s ⊗ₜ[K] a) = s*ψ a := by
      rw [show s ⊗ₜ[K] a = s • ((1 : S) ⊗ₜ[K] a) by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]]
      exact φ.toLinearMap.map_smul s (r a)
    have heq := congrArg σ hxb
    rw [map_mul,hx σ hdσ,hσ,hσ] at heq
    apply hφw
    change φ (x ⊗ₜ[K] b-(1 : S) ⊗ₜ[K] a) = 0
    rw [map_sub,hφ,hφ,one_mul,heq,sub_self]
  let f : S ⊗[K] R →ₐ[S] S ⊗[K] S :=
    Algebra.TensorProduct.map (AlgHom.id S S) R.val
  have hf : IsNilpotent (f w) := hw.map f.toRingHom
  have hproduct : IsNilpotent ((f w)*((1 : S) ⊗ₜ[K] (b : S)⁻¹)) :=
    (Commute.all _ _).isNilpotent_mul_right hf
  have heq : (f w)*((1 : S) ⊗ₜ[K] (b : S)⁻¹) =
      x ⊗ₜ[K] (1 : S)-(1 : S) ⊗ₜ[K] x := by
    simp only [f,w,map_sub,Algebra.TensorProduct.map_tmul,AlgHom.id_apply,
      Subalgebra.val_apply,sub_mul,Algebra.TensorProduct.tmul_mul_tmul,mul_one]
    rw [mul_inv_cancel₀ hb0,← hxb,mul_inv_cancel_right₀ hb0]
  rw [heq] at hproduct
  apply TensorDescent.mem_base_of_nilpotent_tensor_difference x
  simpa only [neg_sub] using hproduct.neg

end
end BinomialPowerSums.DifferentialMatrix
