import BinomialPowerSums.ComplexSeedSimple
import BinomialPowerSums.SeedGaloisFrame

/-!
# The seed connection in the basis of successive derivatives

The order statement gives actual coordinates on the complex seed module.
The connection is transported along this basis. A vector of functions
solving the same scalar equation gives a horizontal functional by pairing
the coefficients with the successive derivatives.
-/

namespace BinomialPowerSums.SeedGalois

open PeriodSubquotient ComplexSeed
open FifthComplex (K L)
open scoped Differential RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {n : ℕ} {u : ℕ → ℂ} (hm : Least u n)

/-- Send the standard vectors to the first n derivatives. -/
def coordinates : (Fin n → K) ≃ₗ[K] spanJets u n :=
  (Module.Basis.span (independent hm)).equivFun.symm

theorem basis_eq (i : Fin n) :
    Module.Basis.span (independent hm) i = (⟨jet u i.val,jet_mem i.isLt⟩ : spanJets u n) :=
  Module.Basis.span_apply _ _

theorem coords_value (v : Fin n → K) :
    (coordinates hm v).val = ∑ i,v i • jet u i.val := by
  let b := Module.Basis.span (independent hm)
  have he : b.equivFun.symm v = ∑ i,v i • b i := b.equivFun_symm_apply v
  change (spanJets u n).subtype (b.equivFun.symm v) = _
  rw [he,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  rw [show b i = _ from basis_eq hm i]
  rfl

def connection : Connection K (Fin n → K) where
  deriv := (coordinates hm).symm.toLinearMap.toAddMonoidHom.comp
    ((moduleOf hm).deriv.comp (coordinates hm).toLinearMap.toAddMonoidHom)
  leibniz a v := by
    change (coordinates hm).symm ((moduleOf hm).deriv (coordinates hm (a • v))) = _
    rw [map_smul,Connection.leibniz,map_add,map_smul,map_smul,LinearEquiv.symm_apply_apply]
    rfl

theorem coords_derivative (v : Fin n → K) :
    coordinates hm ((connection hm).deriv v) = (moduleOf hm).deriv (coordinates hm v) :=
  (coordinates hm).apply_symm_apply _

theorem connection_simple (hs : (moduleOf hm).Simple) : (connection hm).Simple := by
  have := hs.1
  let e := coordinates hm
  refine ⟨e.surjective.nontrivial,fun S hS => ?_⟩
  have ht : (moduleOf hm).Stable (S.map e.toLinearMap) := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,hS v hv,coords_derivative hm v⟩
  rcases hs.2 _ ht with hb|ht'
  · left
    apply eq_bot_iff.mpr
    intro v hv
    have h0 : e.toLinearMap v ∈ S.map e.toLinearMap := ⟨v,hv,rfl⟩
    rw [hb,Submodule.mem_bot] at h0
    rw [Submodule.mem_bot]
    exact e.injective (h0.trans (map_zero e).symm)
  · right
    apply top_unique
    intro v _
    have hv : e.toLinearMap v ∈ S.map e.toLinearMap := ht' ▸ Submodule.mem_top
    obtain ⟨w,hw,he⟩ := hv
    exact e.injective he ▸ hw

variable {F : Type} [Field F] [Algebra K F] [Differential F]

def functional (x : F) : (Fin n → K) →ₗ[K] F where
  toFun v := ∑ i,v i • (Differential.deriv^[i.val]) x
  map_add' a b := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a b := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,
    RingHom.id_apply]

theorem functional_single (x : F) (i : Fin n) :
    functional x (Pi.single i 1) = (Differential.deriv^[i.val]) x := by
  simp [functional,Pi.single_apply,ite_smul]

/-- The coefficients of the discrepancy from the Leibniz rule. -/
def discrepancy (v : Fin n → K) : Fin (n+1) → K :=
  Fin.lastCases 0 (fun i => (connection hm).deriv v i - (v i)′) - Fin.cases 0 v

omit [Differential F] in
theorem discrepancy_value (v : Fin n → K) (x : ℕ → F) :
    ∑ i, discrepancy hm v i • x i.val =
      (∑ i, (connection hm).deriv v i • x i.val) -
      (∑ i, ((v i)′ • x i.val + v i • x (i.val+1))) := by
  simp only [discrepancy,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ (fun i : Fin (n+1) => (Fin.cases 0 v i : K) • x i.val)]
  simp only [Fin.lastCases_castSucc,Fin.lastCases_last,Fin.cases_zero,Fin.cases_succ,
    Fin.val_castSucc,Fin.val_succ,zero_smul,add_zero,zero_add,sub_smul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,sub_sub]

theorem discrepancy_zero (v : Fin n → K) :
    ∑ i, discrepancy hm v i • jet u i.val = 0 := by
  rw [discrepancy_value,← coords_value,sub_eq_zero,coords_derivative]
  change ambient.deriv (coordinates hm v).val = _
  rw [coords_value,map_sum]
  simp only [ambient.leibniz,deriv_jet]

variable [DifferentialAlgebra K F]

theorem functional_solution (x : F)
    (hx : ∀ R : Fin (n+1) → K, (∑ i,R i • jet u i.val) = 0 →
      (∑ i,algebraMap K F (R i) * Differential.deriv^[i.val] x) = 0) :
    (connection hm).IsSolution (functional x) := by
  intro v
  have h := hx _ (discrepancy_zero hm v)
  simp only [← Algebra.smul_def] at h
  rw [discrepancy_value hm v (fun k => Differential.deriv^[k] x),sub_eq_zero] at h
  change (∑ i,v i • (Differential.deriv^[i.val]) x)′ = ∑ i,
    (connection hm).deriv v i • (Differential.deriv^[i.val]) x
  rw [h,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.iterate_succ_apply',Algebra.smul_def,Derivation.leibniz,deriv_algebraMap]
  simp only [smul_eq_mul,Algebra.smul_def]
  ring

end
end BinomialPowerSums.SeedGalois
