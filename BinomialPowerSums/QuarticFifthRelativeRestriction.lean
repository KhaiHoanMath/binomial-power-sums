import BinomialPowerSums.QuarticFifthRelativeCore
import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# Restriction to embedded complete solution fields

A differential automorphism preserves the image of a complete fundamental
solution field when all ambient constants come from the constant base.
The preservation statement is proved first for the solution ring and then
for its fraction field; it gives an actual restricted differential
automorphism together with the exact intertwining identity.
-/

namespace BinomialPowerSums.DifferentialMatrix
open scoped Differential
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C K E S n : Type*} [Field C] [Field K] [Field E] [Field S]
  [Algebra C K] [Algebra K E] [Algebra K S] [Algebra C S]
  [IsScalarTower C K S] [Differential K] [Differential E] [Differential S]
  [DifferentialAlgebra K S]
  [Fintype n] [DecidableEq n]

theorem differential_fieldRange_stable
    (hc : ∀ a : S, a′ = 0 → ∃ c : C, a = algebraMap C S c)
    (A : Matrix n n K) (Y : (Matrix n n E)ˣ)
    (hY : derivative Y.val = A.map (algebraMap K E)*Y.val)
    [IsFractionRing (solutionRing (K := K) Y) E]
    (f : E →ₐ[K] S) (hf : ∀ x, f x′ = (f x)′)
    (τ : S ≃ₐ[K] S) (hτ : ∀ x, τ x′ = (τ x)′) (x : E) :
    τ (f x) ∈ f.fieldRange := by
  let Z := mapUnit f.toRingHom Y
  have hZ : derivative Z.val = A.map (algebraMap K S)*Z.val := by
    rw [mapUnit_val,derivative_map f.toRingHom (fun x => (hf x).symm),hY]
    change f.toRingHom.mapMatrix (_*_) = _
    rw [map_mul]
    congr 1
    ext i j
    exact f.commutes (A i j)
  have hstable := differential_solutionRing_map_eq hc A Z hZ τ hτ
  have hr (a : solutionRing (K := K) Y) : τ (f (a : E)) ∈ f.fieldRange := by
    have ha : f (a : E) ∈ solutionRing (K := K) Z := by
      rw [← image_solutionRing f Y]
      exact Subalgebra.mem_map.mpr ⟨a,a.property,rfl⟩
    have hm : τ (f (a : E)) ∈ (solutionRing (K := K) Z).map τ.toAlgHom :=
      Subalgebra.mem_map.mpr ⟨f a,ha,rfl⟩
    rw [hstable,← image_solutionRing f Y] at hm
    obtain ⟨u,_,hu⟩ := Subalgebra.mem_map.mp hm
    exact ⟨u,hu⟩
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (solutionRing (K := K) Y) x
  rw [map_div₀,map_div₀]
  exact f.fieldRange.div_mem (hr a) (hr b)

/-- Differential automorphisms restrict to an embedded complete solution field. -/
theorem exists_differential_restriction
    (hc : ∀ a : S, a′ = 0 → ∃ c : C, a = algebraMap C S c)
    (A : Matrix n n K) (Y : (Matrix n n E)ˣ)
    (hY : derivative Y.val = A.map (algebraMap K E)*Y.val)
    [IsFractionRing (solutionRing (K := K) Y) E]
    (f : E →ₐ[K] S) (hf : ∀ x, f x′ = (f x)′)
    (τ : S ≃ₐ[K] S) (hτ : ∀ x, τ x′ = (τ x)′) :
    ∃ σ : E ≃ₐ[K] E, (∀ x, σ x′ = (σ x)′) ∧
      ∀ x, f (σ x) = τ (f x) := by
  let ψ : E →ₐ[K] f.fieldRange :=
    (τ.toAlgHom.comp f).codRestrict f.fieldRange.toSubalgebra
      (differential_fieldRange_stable hc A Y hY f hf τ hτ)
  let σ₀ : E →ₐ[K] E := f.equivFieldRange.symm.toAlgHom.comp ψ
  have hσ₀ (x : E) : f (σ₀ x) = τ (f x) :=
    congrArg Subtype.val (f.equivFieldRange.apply_symm_apply (ψ x))
  have hτi (x : S) : τ.symm x′ = (τ.symm x)′ := by
    have h := congrArg τ.symm (hτ (τ.symm x))
    simpa only [AlgEquiv.apply_symm_apply,AlgEquiv.symm_apply_apply] using h.symm
  have hsurj : Function.Surjective σ₀ := by
    intro x
    obtain ⟨y,hy⟩ := differential_fieldRange_stable hc A Y hY f hf τ.symm hτi x
    refine ⟨y,f.injective ?_⟩
    change f (σ₀ y) = f x
    change f y = τ.symm (f x) at hy
    rw [hσ₀,hy,τ.apply_symm_apply]
  let σ := AlgEquiv.ofBijective σ₀ ⟨σ₀.injective,hsurj⟩
  refine ⟨σ,?_,hσ₀⟩
  intro x
  apply f.injective
  calc
    f (σ x′) = τ (f x′) := hσ₀ x′
    _ = τ (f x)′ := congrArg τ (hf x)
    _ = (τ (f x))′ := hτ (f x)
    _ = (f (σ x))′ := congrArg Differential.deriv (hσ₀ x).symm
    _ = f (σ x)′ := (hf (σ x)).symm

end
end BinomialPowerSums.DifferentialMatrix
