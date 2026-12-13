import BoundaryStrata.ResolvedOrigin
import BoundaryStrata.PeriodOpen
import BinomialPowerSums.PointGaussManin
import BinomialPowerSums.OpenStratumHypercohomologyReduction

/-! # Geometric origin of the ordinary and alternating families

The operator module of a rational representative is the range of its
jet map. The descended connection belongs to every Serre class containing
the intrinsic Gauss–Manin connections of smooth proper schemes over
ℚ(z). The argument applies at each point of the disk of convergence
specified by the growth bound, in particular at zero.

Each nonempty face is resolved independently. The scalar connection
accounting for the polynomial correction comes from degree zero on
Spec ℚ(z), so no additional generator is needed.
-/

namespace BinomialPowerSums.HarmonicPeriods
open AlgebraicGeometry CategoryTheory RelativeTopDeRham PeriodSubquotient FaceStratumCech
  FaceStratumDeRham SignedBlockCoordinates BoundaryResolution RelativePeriodAlgebra
  Companions FactorCriterion MinimalSolutionTransfer CompanionBasis
open scoped Topology
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter HasDerivedCategory.standard
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 6000

/-- The differential module of the representative is generated, under
subquotients and extensions, by smooth proper Gauss–Manin modules. -/
def HasGeometricOrigin (u : ℕ → ℚ) (growth : ℝ) : Prop :=
  ∀ z : ℂ, growth * ‖z‖ < 1 → ∃ E : Connection K (representativeJetMap u z).range,
    (∀ a, E.deriv ((representativeJetMap u z).rangeRestrict a) =
      (representativeJetMap u z).rangeRestrict (operatorConnection.deriv a)) ∧
    ∀ P : DifferentialProperty.{0,0} K, SerreClosed P → ContainsSmoothProper P → P E

/-- At the origin the connection is uniquely determined by the action
on rational differential operators. In particular, choices made in
the resolutions cannot change this connection. -/
theorem HasGeometricOrigin.at_zero {u : ℕ → ℚ} {growth : ℝ} (h : HasGeometricOrigin u growth) :
    ∃! E : Connection K (representativeJetMap u 0).range,
      (∀ a, E.deriv ((representativeJetMap u 0).rangeRestrict a) =
        (representativeJetMap u 0).rangeRestrict (operatorConnection.deriv a)) ∧
      ∀ P : DifferentialProperty.{0,0} K, SerreClosed P → ContainsSmoothProper P → P E := by
  obtain ⟨D, hD, hP⟩ := h 0 (by simp)
  refine ⟨D, ⟨hD, hP⟩, fun E hE => ?_⟩
  have hd : E.deriv = D.deriv := by
    apply AddMonoidHom.ext
    intro v
    obtain ⟨a, ha⟩ := v.property
    have hv : (representativeJetMap u 0).rangeRestrict a = v := Subtype.ext ha
    rw [← hv, hE.1, hD]
  cases E with
  | mk d _hdE =>
    cases D with
    | mk d' _hdD =>
      change d = d' at hd
      subst d'
      rfl

/-- Every operator relation at the origin is stable under differentiation. -/
theorem HasGeometricOrigin.kernel_stable {u : ℕ → ℚ} {growth : ℝ} (h : HasGeometricOrigin u growth) :
    operatorConnection.Stable (LinearMap.ker (representativeJetMap u 0)) := by
  obtain ⟨D, hD, _⟩ := h 0 (by simp)
  intro a ha
  have he : (representativeJetMap u 0).rangeRestrict a = 0 :=
    Subtype.ext (LinearMap.mem_ker.mp ha)
  apply LinearMap.mem_ker.mpr
  have hz : (representativeJetMap u 0).rangeRestrict (operatorConnection.deriv a) = 0 := by
    rw [← hD, he, map_zero]
  exact congrArg Subtype.val hz

/-- The same geometric origin holds for the differential operator
module modulo its full annihilator, via the horizontal first isomorphism. -/
theorem HasGeometricOrigin.operatorQuotient {u : ℕ → ℚ} {growth : ℝ} (h : HasGeometricOrigin u growth)
    {P : DifferentialProperty.{0,0} K} (hP : SerreClosed P) (hs : ContainsSmoothProper P) :
    P (operatorConnection.quotient _ h.kernel_stable) := by
  obtain ⟨E, hD, hE⟩ := h 0 (by simp)
  let J := representativeJetMap u 0
  let e := J.quotKerEquivRange
  refine hP.equiv E _ e.symm ?_ (hE P hP hs)
  intro x
  obtain ⟨a, rfl⟩ := J.surjective_rangeRestrict x
  exact (congrArg e.symm (hD a)).trans
    ((e.symm_apply_apply (Submodule.Quotient.mk (operatorConnection.deriv a))).trans
      (congrArg (operatorConnection.quotient _ h.kernel_stable).deriv
        (e.symm_apply_apply (Submodule.Quotient.mk a)).symm))

/-- Resolve each nonempty face of a block, in all required degrees. -/
theorem openStrata_of_smoothProper {t c : ℕ} (B : MvPolynomial (Index t c) K)
    (P : DifferentialProperty.{0,0} K) (hP : SerreClosed P) (hs : ContainsSmoothProper P)
    (d : ℕ) : OpenStrataHypercohomologyMember B P d := by
  intro v hv q _
  exact ResolvedOpen.face_property B (selectedFaces v) (faceModel B v hv)
    (face_smoothProperCompactification B v hv).2.2.2.2 P hP hs q

/-- The point and each face cohomology in the period reduction are in
the given Serre class. This gives a statement independent of any choices
of block polynomials or compactifications. -/
theorem geometricOrigin_of_openStrata {s r : ℕ} {u : ℕ → ℚ} {growth : ℝ}
    (h : HasOpenStratumHypercohomologyReduction s r u growth) : HasGeometricOrigin u growth := by
  obtain ⟨_, B, h⟩ := h
  intro z hz
  obtain ⟨E, hD, hE⟩ := h z hz
  refine ⟨E, hD, fun P hP hs => hE P hP ?_ ?_⟩
  · exact PointGaussManin.pointConnection_mem hP (hs _ (𝟙 (Spec (.of K))) 0)
  · exact fun j e _ => openStrata_of_smoothProper (clearedPole s e (B j e)) P hP hs _

/-- Geometric origin for every rational representative of a least-order
ordinary binomial-power recurrence at exponent at least two. -/
theorem ordinary_minimal_geometric_origin {s d : ℕ} (hs : 0 < s)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (ordinary (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (ordinary (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    HasGeometricOrigin u ((2:ℝ)^(s+1)) := by
  obtain ⟨_, _, H⟩ := ordinary_minimal_affine_quotient Q hl hm hf u hu
  exact geometricOrigin_of_openStrata (hasOpenStratumHypercohomologyReduction
    (H.open_stratum_reduction hs))

/-- Geometric origin for every rational representative of a least-order
alternating recurrence at exponent at least two, in the normalized variable. -/
theorem alternating_minimal_geometric_origin {s d : ℕ} (hs : 0 < s)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    HasGeometricOrigin u (((2:ℝ)^(s+1))^2) := by
  obtain ⟨_, _, H⟩ := alternating_minimal_affine_quotient hs Q hl hm hf u hu
  exact geometricOrigin_of_openStrata (hasOpenStratumHypercohomologyReduction
    (H.open_stratum_reduction hs))

end
end BinomialPowerSums.HarmonicPeriods
