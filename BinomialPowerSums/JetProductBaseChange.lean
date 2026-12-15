import BinomialPowerSums.JetProductCriterion
import BinomialPowerSums.OrdinaryCriticalPV
import BinomialPowerSums.SeedBlocksPlace

/-!
# Localizing a generated fundamental solution field

Apply Picard–Vessiot existence after changing the base to the translated
Laurent field. Comparison over the original parameter embeds the whole
joint field at once. Consequently a local symmetry induces one global
automorphism, with the restrictions to all factors still compatible.
-/

namespace BinomialPowerSums.JetProduct

open Set SeedGalois CompanionJets
open FifthComplex (K L)
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 10000


open JetExtension DifferentialMatrix

variable {S F U : Type} [Field S] [Algebra K S] [Differential S] [DifferentialAlgebra K S]
  [Field F] [Algebra K F] [Algebra ℂ F] [Differential F] [IsScalarTower ℂ K F]
  [DifferentialAlgebra K F] [Field U] [Algebra K U] [Algebra ℂ U] [Differential U]
  [IsScalarTower ℂ K U] [DifferentialAlgebra K U]

private theorem embed_solution {n : Type} [Fintype n] [DecidableEq n]
    (hc : ∀ x : S, x′ = 0 → ∃ c : ℂ, x = algebraMap K S (algebraMap ℂ K c))
    (hu : ∀ x : U, x′ = 0 ↔ ∃ c : ℂ, x = algebraMap ℂ U c)
    (A : Matrix n n K) (Y : (Matrix n n S)ˣ) (Z : (Matrix n n U)ˣ)
    (hy : derivative Y.val = A.map (algebraMap K S) * Y.val)
    (hz : derivative Z.val = A.map (algebraMap K U) * Z.val)
    [IsFractionRing (solutionRing (K:=K) Y) S] :
    ∃ φ : S →ₐ[K] U, ∀ x, φ x′ = (φ x)′ := by
  let : Algebra ℂ S := ((algebraMap K S).comp (algebraMap ℂ K)).toAlgebra
  let : IsScalarTower ℂ K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h0 (c : ℂ) : (algebraMap ℂ S c)′ = 0 := by
    rw [IsScalarTower.algebraMap_apply ℂ K S,deriv_algebraMap,
      FifthSolutionField.base_constant_derivative,map_zero]
  let R := solutionRing (K:=K) Y
  let T := solutionRing (K:=K) Z
  let := ringDifferential A Y hy
  let := ringDifferential A Z hz
  have : DifferentialAlgebra R S := ⟨fun _ => rfl⟩
  obtain ⟨e,he⟩ := exists_solutionRing_equiv (C:=ℂ) hc h0 (fun a => (hu a).mp)
    (fun c => (hu _).mpr ⟨c,rfl⟩) A Y Z hy hz
  let f := T.val.comp e.toAlgHom
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  let φ : S →ₐ[K] U := IsFractionRing.liftAlgHom hf
  have hφ (a : R) : φ (a : S) = (e a : U) :=
    IsFractionRing.lift_algebraMap (g:=f.toRingHom) hf a
  refine ⟨φ,fun x => ?_⟩
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective R x
  have hd (a : R) : ((a : S)′) = (a′ : R) := rfl
  have ht (a : T) : ((a : U)′) = (a′ : T) := rfl
  change φ (((a : S) / (b : S))′) = (φ ((a : S) / (b : S)))′
  simp only [map_div₀,Derivation.leibniz_div,smul_eq_mul,map_mul,map_sub,
    map_inv₀,map_pow,hd,hφ,ht]
  rw [he a,he b]


theorem local_model (F : Type) [Field F] [Algebra K F] [Algebra ℂ F] [Differential F]
    [IsScalarTower ℂ K F] [DifferentialAlgebra K F]
    (hF : ∀ a : F, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ F c)
    (h : Generated S)
    (hc : ∀ x : S, x′ = 0 → ∃ c : ℂ, x = algebraMap K S (algebraMap ℂ K c)) :
    ∃ (V : Type) (_ : Field V) (_ : Algebra K V) (_ : Algebra F V) (_ : Algebra ℂ V)
      (_ : IsScalarTower K F V) (_ : IsScalarTower ℂ K V) (_ : IsScalarTower ℂ F V)
      (_ : Differential V) (_ : DifferentialAlgebra K V) (_ : DifferentialAlgebra F V)
      (φ : S →ₐ[K] V), (∀ x, φ x′ = (φ x)′) ∧
      (∀ a : V, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ V c) ∧
      (∀ x : V, (∀ τ : V ≃ₐ[F] V, (∀ y, (τ y)′ = τ y′) → τ x = x) →
        ∃ a : F, algebraMap F V a = x) ∧
      ∀ τ : V ≃ₐ[F] V, (∀ y, (τ y)′ = τ y′) → ∃ σ : automorphisms S,
        ∀ x, φ (σ.val x) = τ (φ x) := by
  obtain ⟨n,_,_,A,Y,hy,hgen⟩ := h
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  obtain ⟨V,_,_,_,_,_,_,Z,hz,_,hv⟩ := pv_base_change hF A Y hy
  let : Algebra K V := ((algebraMap F V).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower K F V := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℂ K V := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ F V,IsScalarTower.algebraMap_apply ℂ K F]; rfl)
  have : DifferentialAlgebra K V := by
    refine ⟨fun a => ?_⟩
    rw [IsScalarTower.algebraMap_apply K F V,deriv_algebraMap,deriv_algebraMap,
      IsScalarTower.algebraMap_apply K F V]
  obtain ⟨φ,hφ⟩ := embed_solution hc hv A Y Z hy hz
  refine ⟨V,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    φ,hφ,hv,?_,?_⟩
  · exact fixed_element_mem_base (C:=ℂ) (fun a => (hv a).mp)
      (fun c => (hv _).mpr ⟨c,rfl⟩) _ Z hz
  · intro τ hτ
    obtain ⟨σ,hσ,he⟩ := exists_differential_restriction (C:=ℂ)
      (fun a => (hv a).mp) _ Y hy φ hφ (τ.restrictScalars K) (fun x => (hτ x).symm)
    exact ⟨⟨σ,fun x => (hσ x).symm⟩,he⟩

end
end BinomialPowerSums.JetProduct
