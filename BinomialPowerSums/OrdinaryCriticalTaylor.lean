import BinomialPowerSums.OrdinaryCriticalSpectrum
import BinomialPowerSums.OrdinaryCriticalMotion
import BinomialPowerSums.SeedBlocksPlace
import BinomialPowerSums.SignedCriticalTaylor

/-!
# Taylor hyperplanes and nonsplitting at the critical points

At every nonzero finite point both seed equations admit a hyperplane
of Taylor solutions. The proof uses the minimum-width recurrence,
whose associated differential equation generally has excess order.
Restriction to the minimal equation takes place in the constant span
of those Taylor solutions.
-/

namespace BinomialPowerSums.SeedGalois

open PrimeJet PascalRows ComplexSeed
open FifthComplex (K L)
open scoped Differential RatFunc PowerSeries LaurentSeries Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 6500

local instance ocTaylorDiffL : Differential L := ⟨CompanionJets.laurentD⟩
local instance ocTaylorCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance (priority := 2500) ocTaylorModL : Module ℂ L := Algebra.toModule
local instance (priority := 2501) ocTaylorSmulL : SMul ℂ L := (inferInstance : Algebra ℂ L).toSMul
local instance (priority := 2501) ocTaylorSmulK : SMul ℂ K := (inferInstance : Algebra ℂ K).toSMul

variable {u : ℕ → ℂ} {n : ℕ}

def localInclusion : ℂ⟦X⟧ →ₐ[ℂ] L := {
  emb with
  commutes' := fun a => by
    rw [LaurentSeries.algebraMap_apply]
    exact HahnSeries.ofPowerSeries_C _ }

theorem simple_local_data {z : ℂ} (h : SimpleEquation u z) :
    ∃ (d : ℕ) (R : Fin (d+2) → K) (P : Fin (d+2) → ℂ⟦X⟧),
      PowerSeries.constantCoeff (P (Fin.last (d+1))) = 0 ∧
      PowerSeries.coeff 1 (P (Fin.last (d+1))) ≠ 0 ∧
      R (Fin.last (d+1)) ≠ 0 ∧
      (∀ j, emb (P j) = place z (R j)) ∧ (∑ i,R i • jet u i.val = 0) := by
  obtain ⟨d,Q,hQ,h0,h1⟩ := h
  let R (j) := algebraMap ℂ[X] K (Q j)
  let P (j) : ℂ⟦X⟧ := Polynomial.taylor z (Q j)
  refine ⟨d,R,P,?_,?_,?_,fun j => (place_poly z _).symm,?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [P,Polynomial.coeff_coe,Polynomial.taylor_coeff_zero,h0]
  · simpa only [P,Polynomial.coeff_coe,Polynomial.taylor_coeff_one] using h1
  · intro he
    have hz := IsFractionRing.injective ℂ[X] K (he.trans (map_zero _).symm)
    exact h1 (by rw [hz]; simp)
  · have he := congrArg emb hQ
    rw [map_sum,map_zero] at he
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
    rw [map_mul,Algebra.smul_def]
    change (((Q i : K) : L) * _) = _
    rw [← RatFunc.coe_coe]
    rfl

private theorem emb_derivatives (f : ℂ⟦X⟧) (j : ℕ) :
    Differential.deriv^[j] (emb f) = emb ((PowerSeries.derivative ℂ)^[j] f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    exact deriv_emb _

theorem manyTaylor_of_simple_equations (hm : Least u n)
    (hs : ∀ z : ℂ, z ≠ 0 → SimpleEquation u z) : ManyTaylor u n := by
  intro z hz
  obtain ⟨d,R,P,h0,h1,hl,hP,hR⟩ := simple_local_data (hs z hz)
  obtain ⟨y,hy,he⟩ := SeedDual.simple_zero d P h0 h1
  let _ : Algebra K L := (place z).toAlgebra
  have : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq (fun a => (place_const z a).symm)
  have : DifferentialAlgebra K L := ⟨place_deriv z⟩
  have hi : LinearIndependent ℂ (fun i => emb (y i)) :=
    hy.map' localInclusion.toLinearMap (LinearMap.ker_eq_bot.mpr emb_injective)
  have hsol (i) : ∑ j, algebraMap K L (R j) * Differential.deriv^[j.val] (emb (y i)) = 0 := by
    have h := congrArg emb (he i)
    simp only [map_sum,map_mul,hP,map_zero] at h
    simp_rw [emb_derivatives]
    exact h
  obtain ⟨w,hw,_,heq,hs'⟩ := fixed_solutions_in_span u hm laurent_constants 1
    _ hi (fun _ => rfl) R hl hR hsol
  have hh (i) : ∃ p, emb p = w i := by
    have hle : Submodule.span ℂ (Set.range (fun i => emb (y i))) ≤
        LinearMap.range localInclusion.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact ⟨y j,rfl⟩
    exact hle (hs' i)
  choose f hf using hh
  refine ⟨f,?_,?_⟩
  · apply LinearIndependent.of_comp localInclusion.toLinearMap
    rw [show localInclusion.toLinearMap ∘ f = w from funext hf]
    exact hw
  · intro i Q hQ
    have h := heq i Q hQ
    rw [← hf] at h
    simp_rw [emb_derivatives] at h
    exact h

theorem ordinary_manyTaylor (r : ℕ) (hr : 2 ≤ r) :
    ManyTaylor (ordinarySeries r) ((r+1)^2/8) :=
  manyTaylor_of_simple_equations (ordinary_least r hr) (ordinary_simple_equation r hr)

theorem alternating_manyTaylor (r : ℕ) (hr : 2 ≤ r) :
    ManyTaylor (alternatingSeries r) (r^2/4) :=
  manyTaylor_of_simple_equations (alternating_least r hr) (alternating_simple_equation r hr)

variable {E : Type} [Field E] [Algebra K E] [Algebra ℂ E] [Differential E]
  [IsScalarTower ℂ K E] [DifferentialAlgebra K E]

theorem Frame.variation_of_place (B : Frame n E) (hm : Least u n)
    (hB : B.D = connection hm) (hn : 0 < n) (z : ℂ) (hs : SimpleEquation u z)
    (hns : ¬ SplitSystem (B.system.map (place z))) : RankOneVariation B.image := by
  obtain ⟨_,R,P,h0,h1,_,hP,hR⟩ := simple_local_data hs
  let _ : Algebra K L := (place z).toAlgebra
  have : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq (fun a => (place_const z a).symm)
  have : DifferentialAlgebra K L := ⟨place_deriv z⟩
  exact B.variation_of_nonsplit u hm hB hn laurent_constants hns localInclusion
    (fun p => (deriv_emb p).symm) P h0 h1 R hP hR

end
end BinomialPowerSums.SeedGalois
