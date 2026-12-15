import BinomialPowerSums.SeedBlocksPlace
import BinomialPowerSums.SeedBlocksLocal
import BinomialPowerSums.SignedCriticalTaylor

/-!
# Laurent expansions at every nonzero finite point

At a point with a hyperplane of Taylor solutions, every scalar fixed
by rank-one variations descends to the unramified Laurent series field.
This holds also at apparent singularities.
-/

namespace BinomialPowerSums.SeedGalois

open ComplexSeed PrimeJet
open FifthComplex (K L)
open scoped Differential RatFunc PowerSeries LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {E : Type} [Field E] [Algebra K E] [Algebra ℂ E] [Differential E]
  [IsScalarTower ℂ K E] [DifferentialAlgebra K E]
  {u : ℕ → ℂ} {n m : ℕ} (B : Frame n E)

local instance : Differential L := ⟨CompanionJets.laurentD⟩
local instance (priority := 2500) : Module ℂ L := Algebra.toModule
local instance (priority := 2501) : SMul ℂ L := (inferInstance : Algebra ℂ L).toSMul
local instance (priority := 2501) : SMul ℂ K := (inferInstance : Algebra ℂ K).toSMul
set_option synthInstance.maxHeartbeats 5000

theorem Frame.taylor_descent (hgen : B.field = ⊤)
    (hm : Least u n) (he : B.D = connection hm) (hn : 0 < n) (hy : ManyTaylor u n)
    (hd : 0 < m) {c : ℂ} (hc : c ≠ 0) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F) (_ : Differential F)
      (_ : DifferentialAlgebra L F) (φ : E →+* F),
      (∀ a, φ (algebraMap K E a) = algebraMap L F (place c a)) ∧
      (∀ a, φ a′ = (φ a)′) ∧
      ∀ x, SmallVariation B m x → ∃ a : L, algebraMap L F a = φ x := by
  obtain ⟨y,hi,hsol⟩ := hy c hc
  have hyv : LinearIndependent ℂ (fun i => emb (y i)) := by
    let f : ℂ⟦X⟧ →ₐ[ℂ] L := {
      emb with
      commutes' := fun a => by
        rw [LaurentSeries.algebraMap_apply]
        exact HahnSeries.ofPowerSeries_C _ }
    exact hi.map' f.toLinearMap (LinearMap.ker_eq_bot.mpr emb_injective)
  let _ : Algebra K L := (place c).toAlgebra
  have : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq (fun a => (place_const c a).symm)
  have : DifferentialAlgebra K L := ⟨place_deriv c⟩
  have hys (i) : LocalSolution u n (emb (y i)) := by
    intro R hR
    have hdiff (k : ℕ) : Differential.deriv^[k] (emb (y i)) =
        emb ((PowerSeries.derivative ℂ)^[k] (y i)) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
        exact deriv_emb _
    simp_rw [hdiff]
    exact hsol i R hR
  obtain ⟨F,_,_,_,_,_,_,φ,hφ,hx⟩ :=
    B.descend_to_local hgen laurent_constants hm he hn _ hyv hys (show n-(n-1) ≤ m by omega)
  exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,φ.toRingHom,
    fun a => (φ.commutes a).trans (IsScalarTower.algebraMap_apply K L F a),hφ,hx⟩

theorem Frame.taylor_square (hgen : B.field = ⊤)
    (hm : Least u n) (he : B.D = connection hm) (hn : 0 < n) (hy : ManyTaylor u n)
    (hd : 0 < m) {c : ℂ} (hc : c ≠ 0) {x : E} (hx : SmallVariation B m x)
    {a : K} (ha : x^2 = algebraMap K E a) : ∃ z : L, z^2 = place c a := by
  obtain ⟨F,_,_,_,_,φ,hφ,_,hf⟩ := B.taylor_descent hgen hm he hn hy hd hc
  obtain ⟨z,hz⟩ := hf x hx
  refine ⟨z,(algebraMap L F).injective ?_⟩
  rw [map_pow,hz,← map_pow,ha,hφ]

end
end BinomialPowerSums.SeedGalois
