import BinomialPowerSums.LowerEulerSystems
import BinomialPowerSums.NilpotentLogFundamental
import BinomialPowerSums.DifferentialVectorSolutions
import BinomialPowerSums.FifthSolutionField
import BinomialPowerSums.QuarticJetGeneration

/-!
# The lower companion systems in the origin logarithm field

The cubic, alternating cubic, and quartic systems have a constructed
invertible fundamental matrix over the same formal logarithm field as
the fifth-power equation. Its generated differential field contains
every derivative of all five lower companions.
-/

namespace BinomialPowerSums.LowerOriginFundamental

open LowerEulerSystems DifferentialMatrix FifthComplex
open scoped Differential PowerSeries LaurentSeries RatFunc Matrix
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter FifthComplex.logarithmAlgebra
  FifthComplex.laurentLogarithmTower FifthComplex.logarithmDifferentialAlgebra
set_option backward.isDefEq.respectTransparency false

local instance lowerOriginLaurentDifferential : Differential L := ⟨CompanionJets.laurentD⟩
local instance lowerOriginLogDifferential : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
local instance lowerOriginLaurentCharZero : CharZero L :=
  charZero_of_injective_algebraMap (algebraMap ℂ L).injective

abbrev embed := QuarticJet.Frobenius.embed
abbrev coefficient := QuarticJet.Frobenius.coefficient

theorem embed_derivative (s : ℂ⟦X⟧) :
    (embed s)′ = embed (PowerSeries.derivative ℂ s) := by
  change FormalLog.derivative L QuarticJet.x⁻¹ (coefficient (PrimeJet.emb s)) = _
  rw [FormalLog.derivative_coefficient]
  change coefficient (CompanionJets.laurentD (PrimeJet.emb s)) = _
  rw [PrimeJet.deriv_emb]
  rfl

theorem embed_parameter : embed PowerSeries.X = algebraMap K E RatFunc.X := by
  change coefficient (PrimeJet.emb PowerSeries.X) = coefficient (algebraMap K L RatFunc.X)
  congr 1
  change ((PowerSeries.X : ℂ⟦X⟧) : L) = ((RatFunc.X : K) : L)
  rw [PowerSeries.coe_X,RatFunc.coe_X]

theorem embed_parameter_ne_zero : embed PowerSeries.X ≠ 0 := by
  rw [embed_parameter]
  exact (map_ne_zero_iff _ (algebraMap K E).injective).mpr RatFunc.X_ne_zero

theorem logarithm_equation :
    embed PowerSeries.X * (QuarticJet.Frobenius.logarithm)′ = 1 :=
  QuarticJet.Frobenius.logEuler_logarithm

/-- The constructed full origin fundamental matrix for all three lower blocks. -/
def fundamental : (Matrix Index Index E)ˣ :=
  logarithmicFundamental embed (originMatrix (K := ℂ))
    origin_constant_nilpotent QuarticJet.Frobenius.logarithm

theorem rational_coefficient :
    (ordinaryRationalMatrix (K := ℂ)).map (algebraMap K E) =
      (embed PowerSeries.X)⁻¹ • (originMatrix (K := ℂ)).map embed := by
  rw [originMatrix_map embed (algebraMap K E) embed_parameter]
  ext i j
  simp only [ordinaryRationalMatrix,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
    map_mul,map_inv₀,embed_parameter]

theorem fundamental_equation :
    derivative (fundamental : Matrix Index Index E) =
      (ordinaryRationalMatrix (K := ℂ)).map (algebraMap K E) * fundamental := by
  have h := logarithmicFundamental_euler embed embed_derivative
    (originMatrix (K := ℂ)) origin_constant_nilpotent
    QuarticJet.Frobenius.logarithm logarithm_equation
  change embed PowerSeries.X • derivative (fundamental : Matrix Index Index E) = _ at h
  have hh := congrArg (fun M : Matrix Index Index E => (embed PowerSeries.X)⁻¹ • M) h
  rw [smul_smul,inv_mul_cancel₀ embed_parameter_ne_zero,one_smul] at hh
  rw [rational_coefficient,Matrix.smul_mul]
  exact hh

/-- The genuine generated lower solution field, inside the fifth origin ambient field. -/
def field : IntermediateField K E := fundamentalField (K := K) fundamental

theorem derivative_mem (x : E) (hx : x ∈ field) : x′ ∈ field :=
  fundamentalField_derivative_mem ordinaryRationalMatrix fundamental fundamental_equation x hx

def source (i : Fin 5) : Index → E := embed ∘ sources i

theorem source_equation (i : Fin 5) :
    vectorDerivative (source i) =
      (ordinaryRationalMatrix (K := ℂ)).map (algebraMap K E) *ᵥ source i := by
  have h : embed PowerSeries.X • vectorDerivative (source i) =
      (originMatrix (K := ℂ)).map embed *ᵥ source i := by
    ext j
    have hs := congrArg embed (congrFun (sources_equation i) j)
    simpa only [theta,map_mul,RingHom.map_mulVec,source,Function.comp_apply,
      vectorDerivative,Pi.smul_apply,smul_eq_mul,embed_derivative] using hs
  have hh := congrArg (fun v : Index → E => (embed PowerSeries.X)⁻¹ • v) h
  rw [smul_smul,inv_mul_cancel₀ embed_parameter_ne_zero,one_smul] at hh
  rw [rational_coefficient,Matrix.smul_mulVec]
  exact hh

theorem source_mem (i : Fin 5) (j : Index) : source i j ∈ field := by
  apply solution_mem_fundamentalField (C := K) _ ordinaryRationalMatrix fundamental
    fundamental_equation (source i) (source_equation i) j
  intro x hx
  obtain ⟨c,hc⟩ := FormalLog.Constants.logarithm_constants x hx
  exact ⟨algebraMap ℂ K c,hc.trans (FifthSolutionField.complex_constant_tower c)⟩

theorem ordinary_cubic_mem (i : Fin 2) :
    coefficient (CompanionJets.series (Companions.ordinaryCompanion 3 i)) ∈ field := by
  fin_cases i
  · exact source_mem 0 (.inl 0)
  · exact source_mem 1 (.inl 0)

theorem alternating_cubic_mem :
    coefficient (CompanionJets.series (fun n => (alternating 3 n : ℚ))) ∈ field :=
  source_mem 2 (.inr (.inl 0))

theorem ordinary_quartic_mem (i : Fin 2) :
    coefficient (CompanionJets.series (Companions.ordinaryCompanion 4 i)) ∈ field := by
  fin_cases i
  · exact source_mem 3 (.inr (.inr 0))
  · exact source_mem 4 (.inr (.inr 0))

theorem companion_mem (l : CompanionJets.Label) (hl : l ∈ QuarticJet.triple)
    (i : Fin l.width) : coefficient (CompanionJets.series (l.companion i)) ∈ field := by
  rcases show l = .ordinary 0 ∨ l = .ordinary 1 ∨ l = .alternating 0 from hl with rfl|rfl|rfl
  · exact ordinary_cubic_mem i
  · exact ordinary_quartic_mem i
  · change Fin 1 at i
    fin_cases i
    change coefficient (CompanionJets.series (Companions.alternatingCompanion 3 0)) ∈ field
    have he : Companions.alternatingCompanion 3 0 = (fun n => (alternating 3 n : ℚ)) :=
      funext (Companions.alternatingCompanion_zero 3)
    rw [he]
    exact alternating_cubic_mem

theorem jet_mem (l : CompanionJets.Label) (hl : l ∈ QuarticJet.triple)
    (i : Fin l.width) (k : ℕ) :
    coefficient (CompanionJets.jet (l.companion i) k) ∈ field := by
  induction k with
  | zero => exact companion_mem l hl i
  | succ k ih =>
    have h := derivative_mem _ ih
    change FormalLog.derivative L QuarticJet.x⁻¹ (coefficient _) ∈ field at h
    rw [FormalLog.derivative_coefficient] at h
    change coefficient (CompanionJets.laurentD _) ∈ field at h
    rwa [CompanionJets.laurentD_jet] at h

/-- Every element of the complete lower derivative field belongs to the
constructed lower Picard–Vessiot field after its natural inclusion. -/
theorem lower_jetField_mem (x : L) (hx : x ∈ CompanionJets.jetField QuarticJet.triple) :
    coefficient x ∈ field := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨l,i⟩,_,k,rfl⟩ := hx
    exact jet_mem l.val l.property i k
  | algebraMap a => exact field.algebraMap_mem a
  | add x y _ _ hx hy => simpa only [map_add] using field.add_mem hx hy
  | mul x y _ _ hx hy => simpa only [map_mul] using field.mul_mem hx hy
  | inv x _ hx => simpa only [map_inv₀] using field.inv_mem hx

end
end BinomialPowerSums.LowerOriginFundamental
