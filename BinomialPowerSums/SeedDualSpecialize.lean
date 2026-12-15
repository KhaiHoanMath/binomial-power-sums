import BinomialPowerSums.SeedDualSpan

/-! # Specialization functionals on the reduced moment space -/

namespace BinomialPowerSums.SeedDual

open TensorChains Module Finset PrimeJet CompanionJets
open scoped PowerSeries LaurentSeries HahnSeries RatFunc Differential
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "K" => RatFunc ℂ
local notation "L" => LaurentSeries ℂ

attribute [local instance] constantsTower
variable {V : Type} [AddCommGroup V] [Module ℂ V]


theorem specialize [FiniteDimensional ℂ V]
    {d : ℕ} (s : Fin d → L) (hi : LinearIndependent K s)
    (W : ℕ → V) (S : Submodule ℂ V) (hw : ∀ n, W n ∈ S) (hd : finrank ℂ S = d)
    (hs : ∀ i, s i ∈ coordinates W) (w : V) (h : w ∈ S) :
    coordinates W = Submodule.span K (Set.range s) ∧
    ∃ φ : L →ₗ[K] L, ∀ f, φ (pairing W f) = algebraMap ℂ L (f w) := by
  classical
  let Y : ℕ → S := fun n ↦ ⟨_, hw n⟩
  let b := Module.finBasis ℂ (Dual ℂ S)
  let B := fun i ↦ pairing Y (b i)
  let M := Submodule.span K (Set.range B)
  have : Module.Finite K M := Module.Finite.span_of_finite _ (Set.finite_range B)
  have hW : coordinates W ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    let g : Dual ℂ S := f.comp S.subtype
    change pairing Y g ∈ M
    rw [← b.sum_repr g, map_sum]
    apply M.sum_mem
    intro i _
    rw [map_smul, smulK]
    exact M.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  have hle : Submodule.span K (Set.range s) ≤ coordinates W :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hs)
  have hc : Fintype.card (Fin (finrank ℂ (Dual ℂ S))) = d := by
    rw [Fintype.card_fin,Subspace.dual_finrank_eq,hd]
  have hdim := Submodule.finrank_mono (hle.trans hW)
  rw [finrank_span_eq_card hi,Fintype.card_fin] at hdim
  have hB : LinearIndependent K B := linearIndependent_iff_card_le_finrank_span.mpr
    (hc.le.trans hdim)
  have he := Submodule.eq_of_le_of_finrank_le (hle.trans hW)
    (by rw [finrank_span_eq_card hi,Fintype.card_fin]; exact (finrank_range_le_card B).trans hc.le)
  refine ⟨le_antisymm (hW.trans_eq he.symm) hle, ?_⟩
  let c := fun i => algebraMap ℂ L (b i ⟨w,h⟩)
  obtain ⟨φ,hφ⟩ := ((Basis.span hB).constr K c).exists_extend
  have hev (i) : φ (pairing Y (b i)) = c i := by
    have e := LinearMap.congr_fun hφ (Basis.span hB i)
    rw [Basis.constr_basis] at e
    simpa [B] using e
  refine ⟨φ,fun f => ?_⟩
  let g : Dual ℂ S := f.comp S.subtype
  change φ (pairing Y g) = algebraMap ℂ L (g ⟨w,h⟩)
  rw [← b.sum_repr g,map_sum,map_sum,LinearMap.sum_apply,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smulK,map_smul,hev,← smulK,LinearMap.smul_apply,smul_eq_mul,
    map_mul,← HahnSeries.C_mul_eq_smul,LaurentSeries.algebraMap_apply]

end
end BinomialPowerSums.SeedDual
