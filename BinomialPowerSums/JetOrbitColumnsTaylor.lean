import BinomialPowerSums.JetOrbitColumnsBound

/-!
# The homogeneous rows at one ordinary or alternating exponent

Each of the first floor((r + 2)/4) canonical companions is a Taylor
solution of the homogeneous scalar operator. Their values are already
known to be independent over the rational functions. This supplies
independent solution columns for the simultaneous orbit argument.
The pullback for the alternating operator uses the derivative in the
original parameter.
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan UnipotentOrbit SeedScalarTaylorContinuation
  SeedScalarProductRankContinuation SeedFactorialContinuation ComplexSeed Companions
open FifthComplex (K L)
open scoped Differential RatFunc LaurentSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] FifthComplex.parameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 5000

local instance columnCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance columnDiffL : Differential L := ⟨CompanionJets.laurentD⟩

theorem columnBounds.independent {m n r : ℕ} {p : Fin m → ℕ → ℚ}
    {P : Prop} (h : columnBounds p n r P) (hg : P) :
    AlgebraicIndependent K (fun z : Σ i : Fin m, Fin (blockLength n r i.val) =>
      CompanionJets.jet (p z.1) z.2.val) := by
  let y := fun j => CompanionJets.jet (p j)
  apply CompanionJets.independent_blocks (s:=fun i : Fin m => blockLength n r i.val)
    (fun i k => y i k.val) (CompanionJets.previous K y Fin.val) Fin.val Fin.val_injective
  · intro i j hj k
    exact IntermediateField.subset_adjoin _ _ ⟨j,hj,k.val,rfl⟩
  · intro i
    exact (h i).2 hg

theorem stable_columns (r : ℕ) (hr : 3 ≤ r) (he : Even r) :
    2 * ((r+2)/4) < (r+1)^2/8 := by
  by_cases h : r ≤ 4
  · obtain ⟨t,ht⟩ := he
    have : r = 4 := by omega
    rw [this]
    decide
  have hq : 4*r + 16 ≤ (r+1)^2 := by nlinarith
  omega

theorem alternating_stable_columns (r : ℕ) (hr : 3 ≤ r) (he : Even r) :
    2 * ((r+2)/4) < r^2/4 := by
  have h := stable_columns r hr he
  have hq : (r+1)^2 ≤ 2*r^2 := by nlinarith
  omega

open FifthComplex

section Ordinary

attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
local instance columnDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩

theorem ordinary_column_bounds (r : ℕ) (hr : 3 ≤ r) :
    columnBounds (fun i : Fin ((r+2)/4) => ordinaryCompanion r i.val)
      ((r+1)^2/8) r (ClassicalImage r (ordinaryFrame r (by omega))) := by
  let φ : L →ₐ[K] E :=
    { QuarticJet.Frobenius.coefficient with commutes' := fun _ => rfl }
  have hb := ordinary_galois r (by omega)
  have hp := ordinary_seed_pairing r (by omega)
  unfold ordinaryFrame at hb hp ⊢
  refine makeFrame_column_bounds hb hp (stable_columns r hr) φ
    (fun a => FormalLog.derivative_coefficient L QuarticJet.x⁻¹ a)
    (fun i => ordinaryCompanion r i.val) ?_ ?_
  · obtain ⟨s,rfl⟩ : ∃ s, r = s+3 := ⟨r-3,by omega⟩
    let l : Fin ((s+3+2)/4) → Fin (CompanionJets.Label.ordinary s).width :=
      fun i => ⟨i.val,by have := i.isLt; simp only [CompanionJets.Label.width]; omega⟩
    exact (LucasRelations.companions_independent (.ordinary s)).comp l
      (fun _ _ h => Fin.ext (congrArg (fun k : Fin (CompanionJets.Label.ordinary s).width =>
        k.val) h))
  · intro i
    let u := fun n => (ordinaryCompanion r i.val n : ℂ)
    have hmem : constantSeries u ∈ restoredProductSpace r := by
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      apply (ordinary_taylor_iff s _).mpr
      exact ⟨Pi.single i 1,fun n => by simp [Pi.single_apply,ite_mul,u]⟩
    refine ⟨⟨constantSeries u,hmem⟩,?_⟩
    change realize (constantSeries u) = _
    rw [realize_constant]
    rfl

theorem ordinary_taylor_columns (r : ℕ) (hr : 3 ≤ r)
    (hg : ClassicalImage r (ordinaryFrame r (by omega))) :
    AlgebraicIndependent K
      (fun z : Σ i : Fin ((r+2)/4), Fin (blockLength ((r+1)^2/8) r i.val) =>
        CompanionJets.jet (ordinaryCompanion r z.1.val) z.2.val) :=
  (ordinary_column_bounds r hr).independent hg

end Ordinary

section Alternating

attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

theorem alternating_column_bounds (r : ℕ) (hr : 3 ≤ r) :
    columnBounds (fun i : Fin ((r+2)/4) => alternatingCompanion r i.val)
      (r^2/4) r (ClassicalImage r (alternatingFrame r (by omega))) := by
  let φ : L →ₐ[K] E :=
    { signedLaurent.toRingHom with commutes' := fun _ => rfl }
  have hb := alternating_galois r (by omega)
  have hp := alternating_seed_pairing r (by omega)
  unfold alternatingFrame at hb hp ⊢
  refine makeFrame_column_bounds hb hp (alternating_stable_columns r hr)
    φ signedLaurent_derivative (fun i => alternatingCompanion r i.val) ?_ ?_
  · obtain ⟨s,rfl⟩ : ∃ s, r = s+3 := ⟨r-3,by omega⟩
    let l : Fin ((s+3+2)/4) → Fin (CompanionJets.Label.alternating s).width :=
      fun i => ⟨i.val,by have := i.isLt; simp only [CompanionJets.Label.width]; omega⟩
    exact (LucasRelations.companions_independent (.alternating s)).comp l
      (fun _ _ h => Fin.ext (congrArg (fun k : Fin (CompanionJets.Label.alternating s).width =>
        k.val) h))
  · intro i
    let u := fun n => (alternatingCompanion r i.val n : ℂ)
    have hmem : constantSeries u ∈ alternatingTaylorDescent r := by
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      apply (alternating_taylor_iff s _).mpr
      exact ⟨Pi.single i 1,fun n => by simp [Pi.single_apply,ite_mul,u]⟩
    obtain ⟨g,hg0,_,ho,he⟩ := (mem_alternatingTaylorDescent_iff _ _).mp hmem
    refine ⟨⟨g,hg0⟩,?_⟩
    change realize g = φ (jet u 0)
    rw [lift_signed_column u g ho he,show φ (jet u 0) = _ from signedLaurent_emb u]
    rfl

theorem alternating_taylor_columns (r : ℕ) (hr : 3 ≤ r)
    (hg : ClassicalImage r (alternatingFrame r (by omega))) :
    AlgebraicIndependent K
      (fun z : Σ i : Fin ((r+2)/4), Fin (blockLength (r^2/4) r i.val) =>
        CompanionJets.jet (alternatingCompanion r z.1.val) z.2.val) :=
  (alternating_column_bounds r hr).independent hg

end Alternating

end
end BinomialPowerSums.SeedGalois
