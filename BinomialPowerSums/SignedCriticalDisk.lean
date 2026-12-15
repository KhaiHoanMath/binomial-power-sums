import BinomialPowerSums.SignedCriticalDiskSpectrum
import BinomialPowerSums.SignedCriticalDiskTaylor
import BinomialPowerSums.SignedCriticalDiskDescent
import BinomialPowerSums.OrdinaryCriticalTaylor

/-!
# Splitting of every smaller seed at the next dominant singularity

For an ordinary or alternating label, the homogeneous system has a
fundamental matrix over the Laurent field at any nonzero point strictly
inside its disk of convergence. In particular it splits at the dominant
point of any label with strictly larger maximal characteristic root.
-/

namespace BinomialPowerSums.SeedGalois

open PrimeJet PascalRows ComplexSeed CompanionJets LucasRelations
open FifthComplex (K L)
open scoped Differential RatFunc PowerSeries LaurentSeries Polynomial
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 6500

local instance diskLaurentDeriv : Differential L := ⟨CompanionJets.laurentD⟩
local instance diskLaurentChar : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance (priority := 2500) diskLaurentModule : Module ℂ L := Algebra.toModule
local instance (priority := 2501) diskLaurentScalar : SMul ℂ L := (inferInstance : Algebra ℂ L).toSMul
local instance (priority := 2501) diskRatScalar : SMul ℂ K := (inferInstance : Algebra ℂ K).toSMul

variable {u : ℕ → ℂ} {n : ℕ} {z : ℂ}
    {E : Type} [Field E] [Algebra K E] [Algebra ℂ E] [Differential E]
    [DifferentialAlgebra K E]

theorem Frame.split_of_regular (B : Frame n E) (hm : Least u n)
    (hB : B.D = connection hm) (h : RegularEquation u z) :
    SplitSystem (B.system.map (place z)) := by
  obtain ⟨d,Q,hQ,h0⟩ := h
  let R (j) := algebraMap ℂ[X] K (Q j)
  let P (j) : ℂ⟦X⟧ := Polynomial.taylor z (Q j)
  have hr : R (Fin.last d) ≠ 0 := by
    intro he
    have hz := IsFractionRing.injective ℂ[X] K (he.trans (map_zero _).symm)
    exact h0 (by rw [hz]; simp)
  have hp : PowerSeries.coeff 0 (P (Fin.last d)) ≠ 0 := by
    simpa only [P,Polynomial.coeff_coe,Polynomial.taylor_coeff_zero] using h0
  have hu : ∑ i, R i • jet u i.val = 0 := by
    have he := congrArg emb hQ
    rw [map_sum,map_zero] at he
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
    rw [map_mul,Algebra.smul_def]
    change (((Q i : K) : L) * _) = _
    rw [← RatFunc.coe_coe]
    rfl
  obtain ⟨y,hy,he⟩ := SeedDual.regular_taylor d P hp
  have hi : LinearIndependent ℂ (fun i => emb (y i)) :=
    hy.map' localInclusion.toLinearMap (LinearMap.ker_eq_bot.mpr emb_injective)
  let _ : Algebra K L := (place z).toAlgebra
  have : DifferentialAlgebra K L := ⟨place_deriv z⟩
  refine B.split_of_basis u hm hB laurent_constants R hr hu _ hi ?_
  intro j
  have hf (f : ℂ⟦X⟧) (k : ℕ) :
      Differential.deriv^[k] (emb f) = emb ((PowerSeries.derivative ℂ)^[k] f) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
      exact deriv_emb _
  have hR (i) : algebraMap K L (R i) = emb (P i) := place_poly z _
  simpa only [hf,hR,map_sum,map_mul,map_zero] using congrArg emb (he j)

variable {f g : Label}

theorem Frame.split_in_disk (B : Frame f.order E)
    (hB : B.D = connection (SeedMixture.least f)) (hz : z ≠ 0)
    (hin : ‖z‖ * f.spectralTop < 1) :
    SplitSystem (B.system.map (place z)) :=
  B.split_of_regular (SeedMixture.least f) hB (regular_in_disk f z hz hin)

theorem Frame.split_at_larger (B : Frame f.order E)
    (hB : B.D = connection (SeedMixture.least f)) (hg : f.spectralTop < g.spectralTop) :
    SplitSystem (B.system.map (place (g.spectralTop:ℂ)⁻¹)) :=
  B.split_in_disk hB g.spectralPoint_ne_zero (Label.inside_larger hg)

theorem Frame.split_at_larger_radius (B : Frame f.order E)
    (hB : B.D = connection (SeedMixture.least f)) (hg : f.spectralTop < g.spectralTop) :
    SplitSystem (B.system.map (place (seedRadius g:ℂ))) := by
  rw [g.seedRadius_eq,Complex.ofReal_inv]
  exact B.split_at_larger hB hg

end
end BinomialPowerSums.SeedGalois
