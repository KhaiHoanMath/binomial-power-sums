import BinomialPowerSums.JetAffineSingleton
import BinomialPowerSums.OrdinaryCriticalImages
import BinomialPowerSums.SignedCriticalPrime

/-!
# Exact prescribed tuples for individual ordinary and alternating powers

The numerical statements refer to one label at a time. The order of each
block is the canonical order in the manuscript. Label indices start at
zero for exponent three.
-/

namespace BinomialPowerSums.CompanionJets

open Set
open scoped RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance 2300] prescribedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 8000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ


open SeedGalois

/-- T_4 has prescribed block lengths 3, 4. -/
theorem alternating_4_jet_theorem :
    IsTranscendenceBasis K (jetTuple {(Label.alternating 1)}) ∧
    Algebra.trdeg K (jetField {(Label.alternating 1)}) = 7 ∧
    relativeDepth (singletonOrder (f := (Label.alternating 1))) = jetLength := by
  have hg : (Label.alternating 1).classicalImage := alternating_four_image
  refine ⟨singleton_prescribed_basis _ hg,?_,singleton_order_depths _ hg⟩
  rw [singleton_trdeg _ hg,show (Label.alternating 1).contribution = 7 from rfl]
  norm_num

/-- T_5 has prescribed block lengths 6, 6. -/
theorem alternating_5_jet_theorem :
    IsTranscendenceBasis K (jetTuple {(Label.alternating 2)}) ∧
    Algebra.trdeg K (jetField {(Label.alternating 2)}) = 12 ∧
    relativeDepth (singletonOrder (f := (Label.alternating 2))) = jetLength := by
  have hg : (Label.alternating 2).classicalImage := alternating_five_image
  refine ⟨singleton_prescribed_basis _ hg,?_,singleton_order_depths _ hg⟩
  rw [singleton_trdeg _ hg,show (Label.alternating 2).contribution = 12 from rfl]
  norm_num

/-- T_6 has prescribed block lengths 8, 7, 9. -/
theorem alternating_6_jet_theorem :
    IsTranscendenceBasis K (jetTuple {(Label.alternating 3)}) ∧
    Algebra.trdeg K (jetField {(Label.alternating 3)}) = 24 ∧
    relativeDepth (singletonOrder (f := (Label.alternating 3))) = jetLength := by
  have hg : (Label.alternating 3).classicalImage := alternating_six_image
  refine ⟨singleton_prescribed_basis _ hg,?_,singleton_order_depths _ hg⟩
  rw [singleton_trdeg _ hg,show (Label.alternating 3).contribution = 24 from rfl]
  norm_num

/-- T_7 has prescribed block lengths 12, 11, 12. -/
theorem alternating_7_jet_theorem :
    IsTranscendenceBasis K (jetTuple {(Label.alternating 4)}) ∧
    Algebra.trdeg K (jetField {(Label.alternating 4)}) = 35 ∧
    relativeDepth (singletonOrder (f := (Label.alternating 4))) = jetLength := by
  have hg : (Label.alternating 4).classicalImage := alternating_classical_four_to_ten (r := 7) (by decide) (by decide)
  refine ⟨singleton_prescribed_basis _ hg,?_,singleton_order_depths _ hg⟩
  rw [singleton_trdeg _ hg,show (Label.alternating 4).contribution = 35 from rfl]
  norm_num

/-- T_8 has prescribed block lengths 15, 14, 16, 16. -/
theorem alternating_8_jet_theorem :
    IsTranscendenceBasis K (jetTuple {(Label.alternating 5)}) ∧
    Algebra.trdeg K (jetField {(Label.alternating 5)}) = 61 ∧
    relativeDepth (singletonOrder (f := (Label.alternating 5))) = jetLength := by
  have hg : (Label.alternating 5).classicalImage := alternating_classical_four_to_ten (r := 8) (by decide) (by decide)
  refine ⟨singleton_prescribed_basis _ hg,?_,singleton_order_depths _ hg⟩
  rw [singleton_trdeg _ hg,show (Label.alternating 5).contribution = 61 from rfl]
  norm_num

/-- T_9 has prescribed block lengths 20, 19, 20, 20. -/
theorem alternating_9_jet_theorem :
    IsTranscendenceBasis K (jetTuple {(Label.alternating 6)}) ∧
    Algebra.trdeg K (jetField {(Label.alternating 6)}) = 79 ∧
    relativeDepth (singletonOrder (f := (Label.alternating 6))) = jetLength := by
  have hg : (Label.alternating 6).classicalImage := alternating_classical_four_to_ten (r := 9) (by decide) (by decide)
  refine ⟨singleton_prescribed_basis _ hg,?_,singleton_order_depths _ hg⟩
  rw [singleton_trdeg _ hg,show (Label.alternating 6).contribution = 79 from rfl]
  norm_num

/-- T_10 has prescribed block lengths 24, 23, 22, 25, 25. -/
theorem alternating_10_jet_theorem :
    IsTranscendenceBasis K (jetTuple {(Label.alternating 7)}) ∧
    Algebra.trdeg K (jetField {(Label.alternating 7)}) = 119 ∧
    relativeDepth (singletonOrder (f := (Label.alternating 7))) = jetLength := by
  have hg : (Label.alternating 7).classicalImage := alternating_classical_four_to_ten (r := 10) (by decide) (by decide)
  refine ⟨singleton_prescribed_basis _ hg,?_,singleton_order_depths _ hg⟩
  rw [singleton_trdeg _ hg,show (Label.alternating 7).contribution = 119 from rfl]
  norm_num

/-- F_5 has prescribed block lengths 4, 4, 4. -/
theorem ordinary_5_jet_theorem :
    IsTranscendenceBasis K (jetTuple {(Label.ordinary 2)}) ∧
    Algebra.trdeg K (jetField {(Label.ordinary 2)}) = 12 ∧
    relativeDepth (singletonOrder (f := (Label.ordinary 2))) = jetLength := by
  have hg : (Label.ordinary 2).classicalImage := ordinary_five_image
  refine ⟨singleton_prescribed_basis _ hg,?_,singleton_order_depths _ hg⟩
  rw [singleton_trdeg _ hg,show (Label.ordinary 2).contribution = 12 from rfl]
  norm_num

/-- F_6 has prescribed block lengths 5, 4, 6. -/
theorem ordinary_6_jet_theorem :
    IsTranscendenceBasis K (jetTuple {(Label.ordinary 3)}) ∧
    Algebra.trdeg K (jetField {(Label.ordinary 3)}) = 15 ∧
    relativeDepth (singletonOrder (f := (Label.ordinary 3))) = jetLength := by
  have hg : (Label.ordinary 3).classicalImage := ordinary_classical_six_to_nine (r := 6) (by decide) (by decide)
  refine ⟨singleton_prescribed_basis _ hg,?_,singleton_order_depths _ hg⟩
  rw [singleton_trdeg _ hg,show (Label.ordinary 3).contribution = 15 from rfl]
  norm_num

/-- F_7 has prescribed block lengths 8, 7, 8, 8. -/
theorem ordinary_7_jet_theorem :
    IsTranscendenceBasis K (jetTuple {(Label.ordinary 4)}) ∧
    Algebra.trdeg K (jetField {(Label.ordinary 4)}) = 31 ∧
    relativeDepth (singletonOrder (f := (Label.ordinary 4))) = jetLength := by
  have hg : (Label.ordinary 4).classicalImage := ordinary_classical_six_to_nine (r := 7) (by decide) (by decide)
  refine ⟨singleton_prescribed_basis _ hg,?_,singleton_order_depths _ hg⟩
  rw [singleton_trdeg _ hg,show (Label.ordinary 4).contribution = 31 from rfl]
  norm_num

/-- F_8 has prescribed block lengths 9, 8, 10, 10. -/
theorem ordinary_8_jet_theorem :
    IsTranscendenceBasis K (jetTuple {(Label.ordinary 5)}) ∧
    Algebra.trdeg K (jetField {(Label.ordinary 5)}) = 37 ∧
    relativeDepth (singletonOrder (f := (Label.ordinary 5))) = jetLength := by
  have hg : (Label.ordinary 5).classicalImage := ordinary_classical_six_to_nine (r := 8) (by decide) (by decide)
  refine ⟨singleton_prescribed_basis _ hg,?_,singleton_order_depths _ hg⟩
  rw [singleton_trdeg _ hg,show (Label.ordinary 5).contribution = 37 from rfl]
  norm_num

/-- F_9 has prescribed block lengths 12, 11, 12, 12, 12. -/
theorem ordinary_9_jet_theorem :
    IsTranscendenceBasis K (jetTuple {(Label.ordinary 6)}) ∧
    Algebra.trdeg K (jetField {(Label.ordinary 6)}) = 59 ∧
    relativeDepth (singletonOrder (f := (Label.ordinary 6))) = jetLength := by
  have hg : (Label.ordinary 6).classicalImage := ordinary_classical_six_to_nine (r := 9) (by decide) (by decide)
  refine ⟨singleton_prescribed_basis _ hg,?_,singleton_order_depths _ hg⟩
  rw [singleton_trdeg _ hg,show (Label.ordinary 6).contribution = 59 from rfl]
  norm_num

end
end BinomialPowerSums.CompanionJets
