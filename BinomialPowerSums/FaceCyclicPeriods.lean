import BinomialPowerSums.FaceTopComparison
import BinomialPowerSums.SheafCyclicPeriods

/-! # Period quotients from the total cohomology of closed block faces

For each block the ordered affine top form defines a class in the total de
Rham complex of the ambient open block and its closed endpoint faces. Taking
the sum of these classes and the polynomial correction gives a cyclic source
for every rational representative of a minimal-recurrence solution.
-/

namespace BinomialPowerSums.HarmonicPeriods

open Filter PeriodSubquotient SignedBlockCoordinates RelativeTopDeRham RelativePeriodAlgebra
open AffineRegular Companions FactorCriterion MinimalSolutionTransfer CompanionBasis FaceStratumCech
open scoped Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
local notation "K" => RatFunc ℚ

variable {s c q : ℕ}

/-- Top cohomology of the complex of a block relative to its closed faces. -/
abbrev FaceBlockTop (B : MvPolynomial (Index s c) K) := FaceH B (s+c-1) 0

instance faceBlockTopModule (B : MvPolynomial (Index s c) K) : Module K (FaceBlockTop B) :=
  inferInstanceAs (Module K (FaceH B (s+c-1) 0))

variable (s : ℕ) (P : Fin q → MvPolynomial (Bool × ℕ) ℚ)
variable (B : Fin q → (e : (Bool × ℕ) →₀ ℕ) → BlockPolynomial e)

/-- Closed-face cohomology of all blocks in an expansion, with the scalar correction. -/
abbrev FacePeriodSum := K × ((j : Fin q) → (e : (P j).support) →
  FaceBlockTop (clearedPole s e.val (B j e.val)))

instance facePeriodSumModule : Module K (FacePeriodSum s P B) := by
  unfold FacePeriodSum
  infer_instance

/-- Componentwise parameter differentiation on the closed-face cohomology classes. -/
def faceSumConnection : Connection K (FacePeriodSum s P B) := by
  letI (j : Fin q) (e : (P j).support) :
      Module K (FaceBlockTop (clearedPole s e.val (B j e.val))) := faceBlockTopModule _
  letI (j : Fin q) :
      Module K ((e : (P j).support) → FaceBlockTop (clearedPole s e.val (B j e.val))) :=
    Pi.module _ _ _
  letI : Module K ((j : Fin q) → (e : (P j).support) →
      FaceBlockTop (clearedPole s e.val (B j e.val))) := Pi.module _ _ _
  exact TorusResidue.scalarConnection.prod (componentConnection fun j =>
    componentConnection fun e : (P j).support =>
      faceHConnection (clearedPole s e.val (B j e.val)) (s + Fintype.card (CubeIndex e.val) - 1) 0)

variable {s}

/-- Comparison of the finite tuples of affine and closed-face classes. -/
def affineFaceSumEquiv (hs : 0 < s) : AffinePeriodSum s P B ≃ₗ[K] FacePeriodSum s P B :=
  (LinearEquiv.refl K K).prodCongr (LinearEquiv.piCongrRight fun j =>
    LinearEquiv.piCongrRight fun e : (P j).support =>
      openTopFaceEquiv (clearedPole s e.val (B j e.val))
        (s + Fintype.card (CubeIndex e.val) - 1) (by omega))

set_option maxHeartbeats 1500000 in
theorem affineFaceSumEquiv_horizontal (hs : 0 < s) : (affineSumConnection s P B).Horizontal
    (faceSumConnection s P B) (affineFaceSumEquiv P B hs).toLinearMap := by
  intro v
  refine Prod.ext rfl (funext fun j => funext fun e => ?_)
  exact openTopFaceEquiv_horizontal (clearedPole s e.val (B j e.val))
    (s + Fintype.card (CubeIndex e.val) - 1) (by omega) (v.2 j e)

/-- The representative germ is a horizontal quotient of a cyclic module in
the total cohomology of the closed-face complexes. -/
def HasFacePeriodQuotient {s q : ℕ} (hs : 0 < s) (u : ℕ → ℚ) (growth : ℝ) : Prop :=
  ∃ (P : Fin q → MvPolynomial (Bool × ℕ) ℚ)
    (A B : Fin q → (e : (Bool × ℕ) →₀ ℕ) → BlockPolynomial e) (p : Polynomial ℚ),
    ∀ z : ℂ, growth * ‖z‖ < 1 → HasCyclicJetQuotient (faceSumConnection s P B)
      (affineFaceSumEquiv P B hs (affineSumClass s P A B p)) (representativeJetMap u z)

set_option maxHeartbeats 1500000 in
theorem HasAffinePeriodQuotientOn.face_quotient (hs : 0 < s) {b : Fin q → ℚ} {u : ℕ → ℚ}
    {growth : ℝ} (h : HasAffinePeriodQuotientOn s b u growth) :
    HasFacePeriodQuotient (q := q) hs u growth := by
  obtain ⟨P, A, B, p, _, hP⟩ := h
  refine ⟨P, A, B, p, fun z hz => ?_⟩
  let f := affineFaceSumEquiv P B hs
  apply (hP z hz).2.2.pullback f.symm.toLinearMap _ (f.symm_apply_apply _)
  intro y
  obtain ⟨v, rfl⟩ := f.surjective y
  change f.symm ((faceSumConnection s P B).deriv (f v)) =
    (affineSumConnection s P B).deriv (f.symm (f v))
  have hh : f ((affineSumConnection s P B).deriv v) = (faceSumConnection s P B).deriv (f v) :=
    affineFaceSumEquiv_horizontal P B hs v
  rw [← hh, f.symm_apply_apply, f.symm_apply_apply]

/-- Horizontal quotient of closed-face classes for every rational representative of an ordinary
minimal-recurrence solution with exponent r=s+1≥3. -/
theorem ordinary_minimal_face_period_quotient {s d : ℕ} (hs : 1 < s)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (ordinary (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (ordinary (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    HasFacePeriodQuotient (q := ((s+1)+1)/2) (by omega : 0 < s) u ((2:ℝ)^(s+1)) := by
  obtain ⟨_, _, H⟩ := ordinary_minimal_affine_quotient Q hl hm hf u hu
  exact H.face_quotient (by omega)

/-- Horizontal quotient of closed-face classes in the normalized alternating variable. -/
theorem alternating_minimal_face_period_quotient {s d : ℕ} (hs : 1 < s)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    HasFacePeriodQuotient (q := (s+1)/2) (by omega : 0 < s) u (((2:ℝ)^(s+1))^2) := by
  obtain ⟨_, _, H⟩ := alternating_minimal_affine_quotient (by omega) Q hl hm hf u hu
  exact H.face_quotient (by omega)

end
end BinomialPowerSums.HarmonicPeriods
