import BinomialPowerSums.SeedConifoldGraph

/-!
# Pullback independence and horizontal evaluation in the Taylor parameter

The columns of the actual frame recover the evaluations of all the jets
on the restored solutions. Since the frame is nonsingular, those jets
remain linearly independent even after extending scalars to ℂ(x).
-/

namespace BinomialPowerSums.SeedGalois

open Module TensorChains SeedJordan FifthComplex
open scoped Differential LaurentSeries RatFunc
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] parameter Frame.baseAlgebra Frame.inclusionAlgebra Frame.baseTower
  Frame.differential Frame.differentialAlgebra Frame.constantAlgebra Frame.constantTower
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 5000

open ComplexSeed QuarticJet.Frobenius SeedFactorialContinuation
  SeedScalarProductRankContinuation SeedJetEvaluation SeedJetCommon SeedPropagation
  SeedScalarTaylorContinuation

local instance horizCharL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
local instance horizDiffL : Differential L := ⟨CompanionJets.laurentD⟩

private theorem makeFrame_column
    {F V : Type} [Field F] [Algebra K F] [Algebra ℂ F]
    [Differential F] [DifferentialAlgebra K F] [AddCommGroup V] [Module ℂ V]
    {n : ℕ} {u : ℕ → ℂ} {hm : Least u n} {hn : 0 < n} {b : Basis (Fin n) ℂ V}
    {y : V →ₗ[ℂ] F} {hi : Function.Injective y}
    {hc : ∀ a : F, a′ = 0 ↔ ∃ c : ℂ,a = algebraMap ℂ F c}
    {he : ∀ w : V, ∀ R : Fin (n+1) → K, (∑ i,R i • jet u i.val) = 0 →
      (∑ i,algebraMap K F (R i) * Differential.deriv^[i.val] (y w)) = 0}
    (i : Fin n) : ∃ w : V, ∀ j : Fin n, (makeFrame hm hn b y hi hc he).matrix j i =
      Differential.deriv^[j.val] (y w) :=
  ⟨b i,fun j => functional_single _ j⟩

section
attribute [local instance] signedAlgebra signedDifferential signedDifferentialAlgebra signedTower
attribute [local instance 2300] signedModule
attribute [local instance 2301] signedSMul

/-- The matrix in z-coordinates, with entries viewed in the ambient field. -/
def coverMatrix (r : ℕ) (hr : 2 ≤ r) : Matrix (Fin (r^2/4)) (Fin (r^2/4)) E :=
  (alternatingFrame r hr).matrix

theorem coverMatrix_isUnit (r : ℕ) (hr : 2 ≤ r) : IsUnit (coverMatrix r hr) :=
  (alternatingFrame r hr).matrix_isUnit

private theorem alternating_column (r : ℕ) (hr : 2 ≤ r) (i : Fin (r^2/4)) :
    ∃ w ∈ restoredAlternatingProductSpace r, ∀ j, (alternatingFrame r hr).matrix j i =
      signedDerivative^[j.val] (realize w) := by
  unfold alternatingFrame
  exact (makeFrame_column (hm := alternating_least r hr)
    (y := realize.comp (restoredAlternatingProductSpace r).subtype)
    (b := _) (hn := _) (hi := _) (hc := _) (he := _) i).elim fun w h => ⟨w.val,w.prop,h⟩

end

local instance horizDiffE : Differential E := ⟨QuarticJet.Frobenius.logDerivative⟩
attribute [local instance] logarithmAlgebra logarithmDifferentialAlgebra ordinaryTower
attribute [local instance 2300] graphModule
attribute [local instance 2301] graphSMul

private theorem ordinary_column (r : ℕ) (hr : 2 ≤ r) (i : Fin ((r+1)^2/8)) :
    ∃ w ∈ restoredProductSpace r, ∀ j, (ordinaryFrame r hr).matrix j i =
      QuarticJet.Frobenius.logDerivative^[j.val] (realize w) := by
  unfold ordinaryFrame
  exact (makeFrame_column (hm := ordinary_least r hr)
    (y := realize.comp (restoredProductSpace r).subtype)
    (b := _) (hn := _) (hi := _) (hc := _) (he := _) i).elim fun w h => ⟨w.val,w.prop,h⟩

private theorem horizontal_independent {n : ℕ} {s : Fin n → L}
    {M : Matrix (Fin n) (Fin n) E} (hM : IsUnit M)
    (φ : Fin n → L →ₗ[K] E) (hφ : ∀ i j, φ i (s j) = M j i) :
    LinearIndependent K s := by
  have h := Matrix.linearIndependent_rows_of_isUnit hM
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro a ha i
  apply (map_eq_zero_iff _ (algebraMap K E).injective).mp
  apply h (fun j => algebraMap K E (a j)) _ i
  funext j
  have he := congrArg (φ j) ha
  simp only [map_sum,map_smul,map_zero,hφ] at he
  simp only [Algebra.smul_def] at he
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  exact he

theorem alternating_horizontal (r : ℕ) (hr : 2 ≤ r) :
    let n := r^2/4
    let M := coverMatrix r hr
    let s : Fin n → L := fun i => signedPull (jet (alternatingSeries r) i.val)
    LinearIndependent K s ∧ ∃ φ : Fin n → L →ₗ[K] E, (∀ i j, φ i (s j) = M j i) ∧
      ∀ i, ∀ x ∈ Submodule.span K (Set.range s),
        φ i (CompanionJets.laurentD x) = QuarticJet.Frobenius.logDerivative (φ i x) := by
  intro n M s
  have hc : Bounded (seed r (-1:ℂ)) := by
    rw [← SeedPropagation.Descent.signed_seed]
    exact bounded_constant _
  let u k := signedPull (jet (alternatingSeries r) k)
  have hu : coefficient (u 0) = realize (seed r (-1)) := by
    rw [← SeedPropagation.Descent.signed_seed]
    exact signedLaurent_emb (alternatingSeries r)
  have hd (a : E) : signedDerivative a = ((-(2 * RatFunc.X))⁻¹ : K) • a′ := by
    rw [Algebra.smul_def,map_inv₀,map_neg,map_mul,map_ofNat,x_map]
    rfl
  have he (k : ℕ) : signedDerivative (coefficient (u k)) = coefficient (u (k+1)) := by
    change signedDerivative (signedLaurent (jet (alternatingSeries r) k)) =
      signedLaurent (jet (alternatingSeries r) (k+1))
    rw [signedLaurent_derivative]
    exact congrArg signedLaurent (deriv_jet _ _)
  have hp (i : Fin n) : ∃ φ : L →ₗ[K] E, (∀ j, φ (s j) = M j i) ∧
      ∀ x ∈ Submodule.span K (Set.range s),
        φ (CompanionJets.laurentD x) = QuarticJet.Frobenius.logDerivative (φ x) := by
    obtain ⟨w,hw,hw'⟩ := alternating_column r hr i
    obtain ⟨φ,hφ,hφ'⟩ := projection_euler hc (bounded_alternating hr hw)
      (complex_alternating r hr).1 hw u hu signedDerivative _ hd he n
    exact ⟨φ,fun j => (hφ j.val).trans (hw' j).symm,hφ'⟩
  choose φ hφ hφ' using hp
  exact ⟨horizontal_independent (coverMatrix_isUnit r hr) φ hφ,φ,hφ,hφ'⟩

theorem ordinary_horizontal (r : ℕ) (hr : 2 ≤ r) :
    let n := (r+1)^2/8
    let B := ordinaryFrame r hr
    let s : Fin n → L := fun i => jet (ordinarySeries r) i.val
    LinearIndependent K s ∧ ∃ φ : Fin n → L →ₗ[K] E, (∀ i j, φ i (s j) = B.matrix j i) ∧
      ∀ i, ∀ x ∈ Submodule.span K (Set.range s),
        φ i (CompanionJets.laurentD x) = QuarticJet.Frobenius.logDerivative (φ i x) := by
  intro n B s
  have hc : Bounded (seed r (1:ℂ)) := by
    rw [← SeedPropagation.Descent.ordinary_seed]
    exact bounded_constant _
  let u k := jet (ordinarySeries r) k
  have hu : coefficient (u 0) = realize (seed r 1) := by
    rw [← SeedPropagation.Descent.ordinary_seed,realize_constant]
    rfl
  have hd (a : E) : QuarticJet.Frobenius.logDerivative a = (1:K) • a′ := by
    rw [one_smul]
    rfl
  have he (k : ℕ) : QuarticJet.Frobenius.logDerivative (coefficient (u k)) =
      coefficient (u (k+1)) := by
    exact (FormalLog.derivative_coefficient L _ (u k)).trans
      (congrArg coefficient (deriv_jet _ _))
  have hp (i : Fin n) : ∃ φ : L →ₗ[K] E, (∀ j, φ (s j) = B.matrix j i) ∧
      ∀ x ∈ Submodule.span K (Set.range s),
        φ (CompanionJets.laurentD x) = QuarticJet.Frobenius.logDerivative (φ x) := by
    obtain ⟨w,hw,hw'⟩ := ordinary_column r hr i
    obtain ⟨φ,hφ,hφ'⟩ := projection_euler hc (bounded_ordinary hr hw)
      (complex_ordinary r hr).1 hw u hu _ _ hd he n
    exact ⟨φ,fun j => (hφ j.val).trans (hw' j).symm,hφ'⟩
  choose φ hφ hφ' using hp
  exact ⟨horizontal_independent B.matrix_isUnit φ hφ,φ,hφ,hφ'⟩

end
end BinomialPowerSums.SeedGalois
