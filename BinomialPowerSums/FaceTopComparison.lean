import BinomialPowerSums.FaceCohomologyConnection

/-! # The scalar period module and the closed-face total

At the spatial dimension the next differential vanishes. Evaluating a top form
in the ordered frame identifies the cohomology of the relative complex with
its divergence quotient. The comparison with the closed-face total therefore
applies directly to the module in which the rational period classes live.
-/

namespace BinomialPowerSums.FaceStratumCech

open RelativeTopDeRham PeriodSubquotient
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {K : Type*} [Field K] {t c : ℕ} (B : MvPolynomial (Index t c) K)

private def allCycles {X Y : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    (d : X →ₗ[K] Y) (hd : ∀ x, d x = 0) : LinearMap.ker d ≃ₗ[K] X where
  toFun := Subtype.val
  invFun x := ⟨x, hd x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def allCyclesQuotient {X Y Z : Type*} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    (i : X →ₗ[K] Y) (d : Y →ₗ[K] Z) (hd : ∀ x, d x = 0) :
    LinearCohom i d ≃ₗ[K] (Y ⧸ LinearMap.range i) :=
  Submodule.Quotient.equiv _ _ (allCycles d hd) <| by
    ext y
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ha
    · intro hy
      exact ⟨⟨y, hd y⟩, hy, rfl⟩

private def frameTopComparison {d n : ℕ} (e : Index t c ≃ Fin d) (hd : d = n+1) :
    LinearCohom (frameD B e n) (frameD B e (n+1)) ≃ₗ[K] OpenTop B := by
  subst d
  exact (allCyclesQuotient (frameD B e n) (frameD B e (n+1))
    (fun _ => Subtype.ext (above_top_eq_zero _))).trans (affineTopCohomologyEquiv B e)

/-- The module of scalar relative top forms modulo relative divergences is
the top cohomology of the total complex of all closed faces. -/
def openTopFaceEquiv (n : ℕ) (hd : t+c = n+1) : OpenTop B ≃ₗ[K] FaceH B n 0 :=
  (frameTopComparison B finSumFinEquiv hd).symm.trans (affineRelativeFaceCohomologyEquiv B n)

/-- In spatial dimension zero the calculation uses degree-zero kernels directly. -/
def pointOpenTopFaceEquiv (B : MvPolynomial (Index 0 0) K) :
    OpenTop B ≃ₗ[K] LinearMap.ker (faceLinearD B 0 0) :=
  (pointCohomologyEquiv B).symm.trans
    ((allCycles (affineRelativeD B 0) (fun _ => Subtype.ext (above_top_eq_zero _))).symm.trans
      (relativeFaceDegreeZeroEquiv B 0))

variable [Differential K]

private def frameHConnection {d : ℕ} (e : Index t c ≃ Fin d) (n : ℕ) :
    Connection K (LinearCohom (frameD B e n) (frameD B e (n+1))) :=
  cohomologyConnection _ _ _ _ _ (frameD_horizontal B e n) (frameD_horizontal B e (n+1))

private theorem frameTopComparison_horizontal {d n : ℕ} (e : Index t c ≃ Fin d) (hd : d = n+1) :
    (frameHConnection B e n).Horizontal (openConnection B) (frameTopComparison B e hd).toLinearMap := by
  subst d
  intro x
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact affineTopCohomologyEquiv_horizontal B e (Submodule.Quotient.mk a.1)

/-- The scalar top-degree comparison preserves differentiation in the parameter. -/
theorem openTopFaceEquiv_horizontal (n : ℕ) (hd : t+c = n+1) :
    (openConnection B).Horizontal (faceHConnection B n 0) (openTopFaceEquiv B n hd).toLinearMap := by
  intro x
  let e := frameTopComparison B finSumFinEquiv hd
  have h : e.symm ((openConnection B).deriv x) = (affineHConnection B n).deriv (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (calc
      e ((affineHConnection B n).deriv (e.symm x)) = (openConnection B).deriv (e (e.symm x)) :=
        frameTopComparison_horizontal B finSumFinEquiv hd _
      _ = (openConnection B).deriv x := congrArg _ (e.apply_symm_apply _)).symm
  exact (congrArg (affineRelativeFaceCohomologyEquiv B n) h).trans
    (affineRelativeFaceCohomologyEquiv_horizontal B n (e.symm x))

/-- The dimension-zero scalar comparison also commutes with the parameter. -/
theorem pointOpenTopFaceEquiv_horizontal (B : MvPolynomial (Index 0 0) K) :
    (openConnection B).Horizontal
      ((faceDiagConnection B 0 0).restrict _ (faceLinearD_horizontal B 0 0).ker_stable)
      (pointOpenTopFaceEquiv B).toLinearMap := by
  intro x
  let e := pointCohomologyEquiv B
  have h : e.symm ((openConnection B).deriv x) = (relativeDegreeConnection B 0).deriv (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (calc
      e ((relativeDegreeConnection B 0).deriv (e.symm x)) = (openConnection B).deriv (e (e.symm x)) :=
        pointCohomologyEquiv_horizontal B _
      _ = (openConnection B).deriv x := congrArg _ (e.apply_symm_apply _)).symm
  apply Subtype.ext
  change relativeToZero B 0 (e.symm ((openConnection B).deriv x)) =
    (cochainConnection B 0 0).deriv (relativeToZero B 0 (e.symm x))
  rw [h]
  exact relativeToZero_horizontal B 0 _

end
end BinomialPowerSums.FaceStratumCech
