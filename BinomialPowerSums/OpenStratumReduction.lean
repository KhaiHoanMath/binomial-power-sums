import BinomialPowerSums.FaceColumnFiltration
import BinomialPowerSums.FaceColumnCohomology
import BinomialPowerSums.FaceCyclicPeriods

/-! # Open-stratum reduction for the period modules of both families

For a torus–cube block the relative period class lies in a Serre class once
the ordinary de Rham cohomology of its nonempty open face intersections
belongs to that class. This follows by filtering the actual closed-face total
by its columns. The intersection with no faces is the open block itself.
-/

namespace BinomialPowerSums.FaceStratumCech
open RelativeTopDeRham PeriodSubquotient
noncomputable section
universe u
variable {K : Type u} [Field K] [Differential K] {t c : ℕ} (B : MvPolynomial (Index t c) K)
set_option backward.isDefEq.respectTransparency false

/-- The ordinary de Rham cohomology of the nonempty open strata in degrees
at most d belongs to P. Empty intersections have zero cohomology. -/
def OpenStrataMember (P : DifferentialProperty.{u,u} K) (d : ℕ) : Prop :=
  ∀ v : Fin c → Option Bool, restrictPolynomial v B ≠ 0 →
    P (stratumZeroConnection B (selectedFaces v)) ∧
    ∀ q, q+1 ≤ d → P (stratumHConnection B (selectedFaces v) q)

/-- The positive-degree cohomology of the total is in the Serre class of
the absolute de Rham cohomologies of its nonempty open face intersections. -/
theorem faceHConnection_mem_of_open_strata (n : ℕ) {P : DifferentialProperty.{u,u} K}
    (hP : SerreClosed P) (h : OpenStrataMember B P (n+1)) : P (faceHConnection B n 0) := by
  apply faceHConnection_mem_of_columns B P hP n
  intro i j hj
  cases j with
  | zero =>
    apply hP.of_horizontal_surjective (columnZeroConnection B i) (verticalConnection B i 0)
      (Submodule.mkQ _) (fun _ => rfl) (Submodule.mkQ_surjective _)
    exact columnZero_mem_of_nonempty B i hP (fun v hv => (h v hv).1)
  | succ q =>
    exact columnH_mem_of_nonempty B i q hP (fun v hv => (h v hv).2 q (by omega))

/-- Membership of the original scalar divergence quotient from ordinary
cohomology of the strata, with horizontal comparison on the period class. -/
theorem openTop_mem_of_open_strata (n : ℕ) (hd : t+c=n+1) {P : DifferentialProperty.{u,u} K}
    (hP : SerreClosed P) (h : OpenStrataMember B P (n+1)) : P (openConnection B) := by
  let e := openTopFaceEquiv B n hd
  have he := openTopFaceEquiv_horizontal B n hd
  apply hP.equiv _ _ e.symm _ (faceHConnection_mem_of_open_strata B n hP h)
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  change e.symm ((faceHConnection B n 0).deriv (e x)) = (openConnection B).deriv (e.symm (e x))
  have hxe : e ((openConnection B).deriv x) = (faceHConnection B n 0).deriv (e x) := he x
  rw [← hxe, e.symm_apply_apply, e.symm_apply_apply]

end
end BinomialPowerSums.FaceStratumCech

namespace BinomialPowerSums.HarmonicPeriods
open Filter PeriodSubquotient FaceStratumCech SignedBlockCoordinates RelativeTopDeRham RelativePeriodAlgebra
open Companions FactorCriterion MinimalSolutionTransfer CompanionBasis
open scoped Topology
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter
local notation "K" => RatFunc ℚ

/-- A Serre criterion for the module of germs of an entire solution, expressed
solely in terms of open face strata and the scalar polynomial correction. -/
def HasOpenStratumReduction (s q : ℕ) (u : ℕ → ℚ) (growth : ℝ) : Prop :=
  ∃ (P : Fin q → MvPolynomial (Bool × ℕ) ℚ)
    (B : Fin q → (e : (Bool × ℕ) →₀ ℕ) → BlockPolynomial e),
    ∀ z : ℂ, growth * ‖z‖ < 1 → ∃ E : Connection K (representativeJetMap u z).range,
      (∀ a, E.deriv ((representativeJetMap u z).rangeRestrict a) =
        (representativeJetMap u z).rangeRestrict (operatorConnection.deriv a)) ∧
      ∀ C : DifferentialProperty.{0,0} K, SerreClosed C → C TorusResidue.scalarConnection →
        (∀ j, ∀ e ∈ (P j).support, OpenStrataMember (clearedPole s e (B j e)) C
          (s + Fintype.card (CubeIndex e))) → C E

attribute [local irreducible] OpenStrataMember

set_option maxHeartbeats 1800000 in
theorem HasAffinePeriodQuotientOn.open_stratum_reduction {s q : ℕ} (hs : 0 < s) {b : Fin q → ℚ}
    {u : ℕ → ℚ} {growth : ℝ} (h : HasAffinePeriodQuotientOn s b u growth) :
    HasOpenStratumReduction s q u growth := by
  obtain ⟨P, A, B, p, _, H⟩ := h.serre_reduction
  refine ⟨P, B, fun z hz => ?_⟩
  obtain ⟨_, _, E, hd, hE⟩ := H z hz
  refine ⟨E, hd, ?_⟩
  intro C hC hc hb
  apply hE C hC hc
  intro j e he
  have hdim : s + Fintype.card (CubeIndex e) = (s+Fintype.card (CubeIndex e)-1)+1 := by omega
  exact openTop_mem_of_open_strata (clearedPole s e (B j e)) _ hdim hC (hdim ▸ hb j e he)

/-- Open-stratum reduction for each rational ordinary representative. -/
theorem ordinary_minimal_open_stratum_reduction {s d : ℕ} (hs : 1 < s)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (ordinary (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (ordinary (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    HasOpenStratumReduction s (((s+1)+1)/2) u ((2:ℝ)^(s+1)) := by
  obtain ⟨_, _, H⟩ := ordinary_minimal_affine_quotient Q hl hm hf u hu
  exact H.open_stratum_reduction (by omega)

/-- Open-stratum reduction in the normalized alternating variable. -/
theorem alternating_minimal_open_stratum_reduction {s d : ℕ} (hs : 1 < s)
    (Q : Fin (d+1) → RatFunc ℂ) (hl : Q (Fin.last d) ≠ 0)
    (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating (s+1) n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating (s+1) n : ℂ)))
    (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    HasOpenStratumReduction s ((s+1)/2) u (((2:ℝ)^(s+1))^2) := by
  obtain ⟨_, _, H⟩ := alternating_minimal_affine_quotient (by omega) Q hl hm hf u hu
  exact H.open_stratum_reduction (by omega)

end
end BinomialPowerSums.HarmonicPeriods
