import BinomialPowerSums.OrdinaryCriticalMotion
import BinomialPowerSums.SeedDualWronskian

/-!
# Splitting from a full basis of a higher-order equation

Suppose a scalar relation of order d, possibly greater than the seed
order, admits d independent solutions over the local base field. If an
entry of a local fundamental matrix moved under a differential
automorphism, its scalar column would yield one more independent
solution of that relation. The Wronskian rules this out.
-/

namespace BinomialPowerSums.SeedGalois

open DifferentialMatrix ComplexSeed
open FifthComplex (K)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 6000

variable {n d : ℕ} {F : Type} [Field F] [Differential F]
  [Algebra K F] [Algebra ℂ F] [IsScalarTower ℂ K F] [DifferentialAlgebra K F]
  {V : Type} [Field V] [Differential V] [Algebra F V] [DifferentialAlgebra F V]
  [Algebra ℂ V] [IsScalarTower ℂ F V]

omit [DifferentialAlgebra K F] [IsScalarTower ℂ K F] in
private theorem fixed_by_basis
    (hc : ∀ a : V, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ V c)
    (R : Fin (d+1) → K) (hr : R (Fin.last d) ≠ 0)
    (y : Fin d → F) (hi : LinearIndependent ℂ y)
    (he : ∀ j, (∑ i, algebraMap K F (R i) * Differential.deriv^[i.val] (y j)) = 0)
    (τ : V ≃ₐ[F] V) (x : V)
    (hx : (∑ i, algebraMap F V (algebraMap K F (R i)) * Differential.deriv^[i.val] x) = 0) :
    τ x = x := by
  let y' (j) := algebraMap F V (y j)
  have hi' : LinearIndependent ℂ y' :=
    hi.map' (IsScalarTower.toAlgHom ℂ F V).toLinearMap
      (LinearMap.ker_eq_bot.mpr (algebraMap F V).injective)
  by_contra hm
  let z : Fin (d+1) → V := Fin.cons x y'
  have hz : LinearIndependent ℂ z := by
    apply linearIndependent_finSucc.mpr
    simp only [z,Fin.cons_zero]
    refine ⟨hi',fun h => hm ?_⟩
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
    change ∑ i, a i • y' i = x at ha
    rw [← ha]
    simp only [Algebra.smul_def,y',IsScalarTower.algebraMap_apply ℂ F V,
      map_sum,map_mul,τ.commutes]
  have hd (j : Fin d) (k : ℕ) : Differential.deriv^[k] (y' j) =
      algebraMap F V (Differential.deriv^[k] (y j)) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,deriv_algebraMap,Function.iterate_succ_apply']
  apply (map_ne_zero_iff (algebraMap F V) (algebraMap F V).injective).mpr
    ((map_ne_zero_iff (algebraMap K F) (algebraMap K F).injective).mpr hr)
  apply SeedDual.wronskian hc z hz (fun i => algebraMap F V (algebraMap K F (R i)))
  intro j
  refine Fin.cases hx (fun j => ?_) j
  rw [show z j.succ = y' j from Fin.cons_succ _ _ _]
  simpa only [hd,map_sum,map_mul,map_zero] using congrArg (algebraMap F V) (he j)

variable {E : Type} [Field E] [Differential E] [Algebra K E] [Algebra ℂ E]
    [IsScalarTower ℂ K E] [DifferentialAlgebra K E]

omit [IsScalarTower ℂ K F] [IsScalarTower ℂ K E] in
theorem Frame.split_of_basis [CharZero F] (B : Frame n E)
    (u : ℕ → ℂ) (hm : Least u n) (hB : B.D = connection hm)
    (hc : ∀ a : F, a′ = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ F c)
    (R : Fin (d+1) → K) (hr : R (Fin.last d) ≠ 0)
    (hu : ∑ i, R i • jet u i.val = 0)
    (y : Fin d → F) (hi : LinearIndependent ℂ y)
    (he : ∀ j, (∑ i, algebraMap K F (R i) * Differential.deriv^[i.val] (y j)) = 0) :
    SplitSystem (B.system.map (algebraMap K F)) := by
  by_contra hns
  obtain ⟨U, _, _, _, _, _, _, Y, hY, hgen, hcU⟩ := pv_base_change hc B.system B.unit B.equation
  obtain ⟨σ, hσ, i, j, hmove⟩ := move_entry _ hns Y hY hcU
  let : Algebra K U := ((algebraMap F U).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower K F U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : DifferentialAlgebra K U := by
    refine ⟨fun a => ?_⟩
    rw [IsScalarTower.algebraMap_apply K F U,deriv_algebraMap,deriv_algebraMap,
      IsScalarTower.algebraMap_apply K F U]
  have hY' : derivative Y.val = B.system.map (algebraMap K U) * Y.val := hY
  let φ := columnValue Y.val j
  have hd : (connection hm).IsSolution φ := hB ▸ columnValue_horizontal B Y.val hY' j
  let x := φ (seedCoordinates u hm 0)
  have hx (k : ℕ) : φ (seedCoordinates u hm k) = Differential.deriv^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [← seedCoordinates_deriv,← hd,ih,Function.iterate_succ_apply']
  have hz : (∑ i, R i • seedCoordinates u hm i.val) = 0 := by
    apply (SeedGalois.coordinates hm).injective
    rw [map_sum,map_zero]
    apply Subtype.ext
    change (spanJets u n).subtype (∑ i, _) = 0
    simp only [map_sum,map_smul]
    exact (Finset.sum_congr rfl fun i _ => congrArg (R i • ·)
      (seedCoordinates_val u hm i.val)).trans hu
  have hfixed : σ x = x := by
    apply fixed_by_basis hcU R hr y hi he σ x
    have h := congrArg φ hz
    simp only [map_sum,map_smul,hx,map_zero] at h
    simp only [Algebra.smul_def,IsScalarTower.algebraMap_apply K F U] at h
    exact h
  have hσx (k : ℕ) : σ (Differential.deriv^[k] x) = Differential.deriv^[k] x := by
    induction k with
    | zero => exact hfixed
    | succ k ih => rw [Function.iterate_succ_apply',← hσ,ih]
  have hval : Y.val i j = Differential.deriv^[i.val] x := by
    rw [← hx,seedCoordinates_fin]
    exact (columnValue_single Y.val i j).symm
  exact hmove (by rw [hval,hσx])

end
end BinomialPowerSums.SeedGalois
