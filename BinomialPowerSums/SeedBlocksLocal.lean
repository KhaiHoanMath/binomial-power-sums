import BinomialPowerSums.SeedBlocksTransport
import BinomialPowerSums.SeedBlocksCompositum
import BinomialPowerSums.SeedGaloisValues
import BinomialPowerSums.SeedConifoldLocal

/-!
# Descent using a partial local solution basis

Suppose a scalar in the solution field is fixed by all variations
of rank at most m. If the local base field already contains n−m
independent solutions, that scalar descends to the local base field.
One does not need to construct the remaining local solutions.
-/

namespace BinomialPowerSums.SeedGalois.Frame

open Module PeriodSubquotient DifferentialMatrix ComplexSeed
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 6000

variable {n m d : ℕ} {E F L : Type} [Field E] [Field F] [Field L]
  [Algebra K E] [Algebra K F] [Algebra K L]
  [Algebra ℂ E] [Algebra ℂ F] [Algebra ℂ L]
  [Differential E] [Differential F] [Differential L]
  [IsScalarTower ℂ K E] [IsScalarTower ℂ K F] [IsScalarTower ℂ K L]
  [DifferentialAlgebra K E] [DifferentialAlgebra K F] [DifferentialAlgebra K L]
  (B : Frame n E) {u : ℕ → ℂ}

omit [DifferentialAlgebra K E] [IsScalarTower ℂ K E] in
private theorem all_values (x y : Fin n → ℂ) (he : ∀ v, B.value v x = B.value v y) :
    x = y := by
  have hf : Fintype.linearCombination E B.u (fun j => algebraMap ℂ E (x j)) =
      Fintype.linearCombination E B.u (fun j => algebraMap ℂ E (y j)) := by
    apply LinearMap.ext
    intro v
    simpa only [value,Fintype.linearCombination_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul,Algebra.smul_def] using he v
  exact funext fun i => (algebraMap ℂ E).injective
    (congrFun (B.independent.fintypeLinearCombination_injective hf) i)

theorem rank_of_fixed (hm : Least u n) (he : B.D = connection hm)
    (hn : 0 < n) (τ : automorphisms E)
    (y : Fin d → E) (hy : LinearIndependent ℂ y) (hs : ∀ j, LocalSolution u n (y j))
    (hf : ∀ j, τ.val (y j) = y j) :
    finrank ℂ (LinearMap.range ((B.linearAction τ).toLinearMap - 1 : End ℂ (Fin n → ℂ))) ≤ n-d := by
  have hex (j : Fin d) : ∃ x, ∀ v, B.value v x = functional (y j) v := by
    obtain ⟨x,hx⟩ := Connection.constant_coordinates B.D B.u B.horizontal B.independent B.span
      (C := ℂ) (fun a ha => (B.constants a).mp ha) (functional (y j))
      (by rw [he]; exact functional_solution hm _ (hs j))
    exact ⟨x,fun v => by simp only [value,Fintype.linearCombination_apply,Algebra.smul_def,hx]⟩
  choose x hx using hex
  let D : End ℂ (Fin n → ℂ) := (B.linearAction τ).toLinearMap - 1
  have hz (j : Fin d) : x j ∈ LinearMap.ker D := by
    apply LinearMap.mem_ker.mpr
    change B.linearAction τ (x j) - x j = 0
    apply sub_eq_zero.mpr
    apply B.all_values
    intro v
    rw [B.equivariant,hx,functional_equivariant,hf]
  have hi : LinearIndependent ℂ (fun j => (⟨x j,hz j⟩ : LinearMap.ker D)) := by
    let i : Fin n := ⟨0,hn⟩
    let f := (B.value (Pi.single i 1)).comp (LinearMap.ker D).subtype
    apply LinearIndependent.of_comp f
    rw [show f ∘ (fun j => (⟨x j,hz j⟩ : LinearMap.ker D)) = y from ?_]
    · exact hy
    funext j
    change B.value (Pi.single i 1) (x j) = _
    rw [hx,functional_single]
    rfl
  have hl := hi.fintype_card_le_finrank
  have he := D.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at he
  rw [Fintype.card_fin] at hl
  change finrank ℂ (LinearMap.range D) ≤ n-d
  omega

variable [Algebra L F] [IsScalarTower K L F] [IsScalarTower ℂ L F] [DifferentialAlgebra L F]

omit [DifferentialAlgebra K E] [IsScalarTower ℂ K L] [DifferentialAlgebra K L] in
private theorem local_invariance (hgen : B.field = ⊤) (φ : E →ₐ[K] F)
    (hφ : ∀ a, φ a′ = (φ a)′) (hc : ∀ x : F, x′ = 0 ↔ ∃ c : ℂ, x = algebraMap ℂ F c)
    (hm : Least u n) (he : B.D = connection hm) (hn : 0 < n)
    (y : Fin d → L) (hy : LinearIndependent ℂ y) (hs : ∀ j, LocalSolution u n (y j))
    (hd : n-d ≤ m) (x : E) (hx : SmallVariation B m x)
    (τ : F ≃ₐ[L] F) (hτ : ∀ a : F, (τ a)′ = τ a′) : τ (φ x) = φ x := by
  let t : automorphisms F := ⟨τ.restrictScalars K,hτ⟩
  obtain ⟨C,hC,hv⟩ := B.transported φ hφ hc
  obtain ⟨σ,hσ,ha⟩ := B.restrict_transport φ hgen hφ C hv t
  rw [← show φ (σ.val x) = τ (φ x) from hσ x]
  apply congrArg φ
  apply hx σ
  have he' : B.linearAction σ = C.linearAction t := by
    apply LinearEquiv.ext
    intro v
    change (B.actionMatrix σ).mulVec v = (C.actionMatrix t).mulVec v
    rw [ha]
  rw [he']
  refine le_trans (C.rank_of_fixed hm (hC.trans he) hn t (fun j => algebraMap L F (y j))
    ?_ ?_ (fun j => τ.commutes _)) hd
  · exact hy.map' (IsScalarTower.toAlgHom ℂ L F).toLinearMap
      (LinearMap.ker_eq_bot.mpr (algebraMap L F).injective)
  · intro j R hR
    have ht (k : ℕ) : Differential.deriv^[k] (algebraMap L F (y j)) =
        algebraMap L F (Differential.deriv^[k] (y j)) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',ih,deriv_algebraMap,
          Function.iterate_succ_apply']
    simp_rw [ht,IsScalarTower.algebraMap_apply K L F,← map_mul,← map_sum,hs j R hR,map_zero]

/-- All scalars fixed under low-rank variations admit a common local realization. -/
theorem descend_to_local (hgen : B.field = ⊤)
    (hc : ∀ x : L, x′ = 0 ↔ ∃ c : ℂ, x = algebraMap ℂ L c)
    (hm : Least u n) (he : B.D = connection hm) (hn : 0 < n)
    (y : Fin d → L) (hy : LinearIndependent ℂ y) (hs : ∀ j, LocalSolution u n (y j))
    (hd : n-d ≤ m) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : Algebra L F) (_ : IsScalarTower K L F)
      (_ : Differential F) (_ : DifferentialAlgebra L F) (φ : E →ₐ[K] F),
      (∀ a, φ a′ = (φ a)′) ∧
      ∀ x, SmallVariation B m x → ∃ a : L, algebraMap L F a = φ x := by
  obtain ⟨F,_,_,_,_,_,_,_,_,_,_,φ,hφ,hcf,hfr⟩ := B.extension L hgen hc
  refine ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,φ,hφ,?_⟩
  intro x hx
  let Z := mapUnit φ.toRingHom B.unit
  let A := B.system.map (algebraMap K L)
  have hz : derivative Z.val = A.map (algebraMap L F) * Z.val := by
    rw [show Z = mapUnit φ.toRingHom B.unit from rfl,mapUnit_val,
      derivative_map φ.toRingHom (fun a => (hφ a).symm),B.equation]
    change φ.toRingHom.mapMatrix (_*_) = _
    rw [map_mul]
    congr 1
    ext i j
    exact (φ.commutes _).trans (IsScalarTower.algebraMap_apply K L F _)
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  exact fixed_element_mem_base (C := ℂ) (fun a ha => (hcf a).mp ha)
    (fun c => (hcf _).mpr ⟨c,rfl⟩) A Z hz (φ x)
      (B.local_invariance hgen φ hφ hcf hm he hn y hy hs hd x hx)

end
end BinomialPowerSums.SeedGalois.Frame
