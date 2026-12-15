import BinomialPowerSums.OrthogonalCurves
import BinomialPowerSums.SeedGaloisValues
import BinomialPowerSums.SeedGaloisUnipotent

/-!
# Reflection specialization inside a solution field

The horizontal values at the basis columns generate the field. An
involutive specialization acts on every linear combination of these
columns, and hence commutes with differentiation by horizontality.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan UnipotentOrbit
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
attribute [local instance] Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n r : ℕ} {E : Type} [Field E] [Algebra K E] [Algebra ℂ E]
  [Differential E] [IsScalarTower ℂ K E] [DifferentialAlgebra K E] {B : Frame n E}
  {h : Fin r → ℕ} {χ : Fin r → ℂ}

open OrthogonalClosure OrthogonalClosure.Specialization

namespace Frame

variable (C : Frame n E)

omit [IsScalarTower ℂ K E] [DifferentialAlgebra K E] in
theorem value_single (v : Fin n → K) (j : Fin n) :
    C.value v (Pi.single j 1) = C.u j v := by
  simp [value,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]

omit [IsScalarTower ℂ K E] in
private theorem differential_of_values (hg : C.field = ⊤) (τ : E ≃ₐ[K] E)
    (m : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (hv : ∀ v x, τ (C.value v x) = C.value v (m x)) :
    ∀ z : E, (τ z)′ = τ z′ := by
  intro z
  have hm : z ∈ IntermediateField.adjoin K C.generators := by
    change z ∈ C.field
    rw [hg]
    trivial
  induction hm using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨j,v⟩,rfl⟩ := hz
    change (τ (C.u j v))′ = τ (C.u j v)′
    rw [← C.value_single,hv,C.value_deriv,C.value_deriv,hv]
  | algebraMap a => rw [τ.commutes,deriv_algebraMap,τ.commutes]
  | add x y _ _ hx hy => rw [map_add,map_add,map_add,hx,hy,map_add]
  | mul x y _ _ hx hy =>
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,hx,hy]
  | inv x _ hx =>
    simp only [map_inv₀,Derivation.leibniz_inv,smul_eq_mul,map_mul,map_neg,map_pow,hx]

theorem mem_range_of_values (hg : C.field = ⊤) (τ : E ≃ₐ[K] E)
    (m : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))
    (hv : ∀ v x, τ (C.value v x) = C.value v (m x)) : m ∈ C.linearAction.range := by
  let ρ : automorphisms E := ⟨τ,C.differential_of_values hg τ m hv⟩
  refine ⟨ρ,?_⟩
  have hcol (j : Fin n) :
      (fun i => C.actionMatrix ρ i j) = m (Pi.single j 1) := by
    apply C.actionMatrix_unique
    intro v
    change τ (C.u j v) = _
    rw [← C.value_single,hv]
    simp only [value,Fintype.linearCombination_apply,Algebra.smul_def]
  apply LinearEquiv.ext
  intro x
  rw [← Finset.univ_sum_single x,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h : C.linearAction ρ (Pi.single j 1) = m (Pi.single j 1) := by
    change (C.actionMatrix ρ).mulVec (Pi.single j 1) = _
    rw [← hcol j]
    funext i
    simp only [Matrix.mulVec,dotProduct_single_one]
  have he : (Pi.single j (x j) : Fin n → ℂ) = x j • Pi.single j 1 := by
    rw [← Pi.single_smul',smul_eq_mul,mul_one]
  rw [he,map_smul,h,map_smul]

end Frame

theorem Frame.closed_axes (C : Frame n E) (hg : C.field = ⊤)
    (F : LinearMap.BilinForm ℂ (Fin n → ℂ)) :
    ClosedAxes F C.linearAction.range := by
  intro ι e he w hw hs a
  by_cases ha : F (w a) (w a) = 0
  · exact null F _ ha
  let I := {i | Axis F C.linearAction.range (w i)}
  have hm (i : I) : ∃ σ : automorphisms E, C.linearAction σ = mirror F (w i.val) := i.prop
  choose ρ hρ using hm
  let τ : I → E ≃ₐ[K] E := fun i => (ρ i).val
  let α : I → E := fun i => algebraMap ℂ E (e i.val)
  let s := algebraMap ℂ E (e a)
  have hall (v : Fin n → K) (x : Fin n → ℂ) :
      Special α τ s (C.value v x) (C.value v (mirror F (w a) x)) := by
    apply Curve.special F hw (C.value v) I τ a ha x
    intro i
    rw [← hρ i,C.equivariant]
  have hdata : Data α τ s C.generators := by
    refine ⟨?_,hg,?_⟩
    · let : Infinite I := hs.to_subtype
      exact Set.infinite_range_of_injective ((algebraMap ℂ E).injective.comp
        (he.comp Subtype.val_injective))
    rintro _ ⟨⟨j,v⟩,rfl⟩
    let x : Fin n → ℂ := Pi.single j 1
    change ∃ y, Special α τ s (C.u j v) y ∧ Special α τ s y (C.u j v)
    rw [← C.value_single]
    refine ⟨_,hall v x,?_⟩
    have hh := hall v (mirror F (w a) x)
    rw [involution] at hh
    exact hh
  exact C.mem_range_of_values hg hdata.lift _ fun v x => hdata.lift_eq (hall v x)

end
end BinomialPowerSums.SeedGalois
