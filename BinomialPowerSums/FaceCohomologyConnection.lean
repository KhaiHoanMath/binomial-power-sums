import BinomialPowerSums.FaceCohomologyComparison
import BinomialPowerSums.PeriodLinearCombinations

/-! # Horizontal comparison on closed-face cohomology

The comparison is induced by the ambient-summand inclusion. This map commutes
with the parameter connection on cochains, hence on the quotient of cocycles
by boundaries.
-/

namespace BinomialPowerSums.FaceStratumCech

open RelativeTopDeRham PeriodSubquotient
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {K : Type*} [Field K] {t c : ℕ} (B : MvPolynomial (Index t c) K)

/-- In degree zero both complexes have only cycles. The face equation is the
first component of the total differential and relative closedness is its second. -/
def relativeFaceDegreeZeroEquiv (q : ℕ) :
    LinearMap.ker (affineRelativeD B q) ≃ₗ[K] LinearMap.ker (faceLinearD B 0 q) :=
  LinearEquiv.ofBijective (cycleInclusion B 0 q) <| by
    constructor
    · intro a b he
      exact Subtype.ext (augH_zero_injective B q (congrArg Subtype.val he))
    · intro z
      have hz : faceD B 0 q z.1 = 0 := z.2
      have hf : δ B 0 q z.1 = 0 := congrArg Prod.fst hz
      have hv : vert B 0 q z.1 = 0 := by
        have e := congrArg Prod.snd hz
        change ((-1 : ℤ)^0) • vert B 0 q z.1 = 0 at e
        simpa using e
      obtain ⟨a,ha⟩ := (show z.1 ∈ LinearMap.range (relativeToZero B q) by rw [range_relativeToZero]; exact hf)
      have hac : affineRelativeD B q a = 0 := by
        apply augH_zero_injective B (q+1)
        change relativeToZero B (q+1) (affineRelativeD B q a) = relativeToZero B (q+1) 0
        rw [← vert_relativeToZero, ha, hv, map_zero]
      exact ⟨⟨a,hac⟩,Subtype.ext ha⟩

variable [Differential K]

def lastConnection : (n q : ℕ) → Connection K (AffineRelativeForms B (lastDegree n q))
  | 0,q => relativeDegreeConnection B q
  | n+1,q => lastConnection n (q+1)

def faceDiagConnection : (n q : ℕ) → Connection K (FaceDiag B n q)
  | 0,q => cochainConnection B 0 q
  | n+1,q => (cochainConnection B (n+1) q).prod (faceDiagConnection n (q+1))

private theorem faceTop_horizontal (n q : ℕ) (a : Cochain B n q) :
    CechTotal.top (Cochain B) n q ((cochainConnection B n q).deriv a) =
      (faceDiagConnection B n q).deriv (CechTotal.top (Cochain B) n q a) := by
  cases n with
  | zero => rfl
  | succ n =>
    change (_,0) = (_,(faceDiagConnection B n (q+1)).deriv 0)
    rw [map_zero]
    rfl

theorem lastD_horizontal (n q : ℕ) :
    (lastConnection B n q).Horizontal (lastConnection B (n+1) q) (lastD B n q) := by
  induction n generalizing q with
  | zero => exact fun a => (affineRelativeD_horizontal B a).symm
  | succ n ih => exact ih (q+1)

private theorem faceV_horizontal (n q : ℕ) (a : Cochain B n q) :
    faceV B n q ((cochainConnection B n q).deriv a) =
      (cochainConnection B n (q+1)).deriv (faceV B n q a) := by
  change ((-1 : ℤ)^n) • vert B n q _ = (cochainConnection B n (q+1)).deriv (((-1 : ℤ)^n) • vert B n q a)
  rw [map_zsmul, vert_horizontal B n q]

theorem faceLinearD_horizontal (n q : ℕ) :
    (faceDiagConnection B n q).Horizontal (faceDiagConnection B (n+1) q) (faceLinearD B n q) := by
  intro a
  induction n generalizing q with
  | zero => exact Prod.ext (δ_horizontal B 0 q a) (faceV_horizontal B 0 q a)
  | succ n ih =>
    obtain ⟨x,y⟩ := a
    apply Prod.ext (δ_horizontal B (n+1) q x)
    change CechTotal.top (Cochain B) (n+1) (q+1)
      (faceV B (n+1) q ((cochainConnection B (n+1) q).deriv x)) +
      faceD B n (q+1) ((faceDiagConnection B n (q+1)).deriv y) =
      (faceDiagConnection B (n+1) (q+1)).deriv
        (CechTotal.top _ _ _ (faceV B (n+1) q x) + faceD B n (q+1) y)
    rw [map_add,faceV_horizontal,faceTop_horizontal]
    exact congrArg (_ + ·) (ih (q+1) y)

theorem includeLast_horizontal (n q : ℕ) :
    (lastConnection B n q).Horizontal (faceDiagConnection B n q) (includeLastLinear B n q) := by
  intro a
  induction n generalizing q with
  | zero => exact relativeToZero_horizontal B q a
  | succ n ih =>
    apply Prod.ext
    · exact (cochainConnection B (n+1) q).deriv.map_zero.symm
    · exact ih (q+1) a

/-- The quotient-of-cycles connection on the left. -/
def relativeHConnection (n q : ℕ) : Connection K (RelativeH B n q) :=
  cohomologyConnection _ _ _ _ _ (lastD_horizontal B n q) (lastD_horizontal B (n+1) q)

/-- The quotient-of-cycles connection on the finite closed-face total. -/
def faceHConnection (n q : ℕ) : Connection K (FaceH B n q) :=
  cohomologyConnection _ _ _ _ _ (faceLinearD_horizontal B n q) (faceLinearD_horizontal B (n+1) q)

/-- The cohomology comparison is horizontal over the differential field. -/
theorem relativeFaceCohomologyEquiv_horizontal (n q : ℕ) :
    (relativeHConnection B n q).Horizontal (faceHConnection B n q)
      (relativeFaceCohomologyEquiv B n q).toLinearMap := by
  intro x
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  apply congrArg (Submodule.Quotient.mk : LinearMap.ker (faceLinearD B (n+1) q) → FaceH B n q)
  exact Subtype.ext (includeLast_horizontal B (n+1) q a.1)

/-- The parameter connection on the ordinary relative cohomology in degree m+1. -/
def affineHConnection (m : ℕ) :
    Connection K (LinearCohom (affineRelativeD B m) (affineRelativeD B (m+1))) :=
  cohomologyConnection (relativeDegreeConnection B m) (relativeDegreeConnection B (m+1))
    (relativeDegreeConnection B (m+2)) _ _ (fun a => (affineRelativeD_horizontal B a).symm)
    (fun a => (affineRelativeD_horizontal B a).symm)

private theorem ordinaryRelativeHAt_horizontal (n q m : ℕ) (h : q+n = m) :
    (relativeHConnection B n q).Horizontal (affineHConnection B m)
      (ordinaryRelativeHAt B n q m h).toLinearMap := by
  induction n generalizing q m with
  | zero => subst m; exact fun _ => rfl
  | succ n ih => exact ih (q+1) m (by omega)

/-- In ordinary degrees, the relative-to-face comparison commutes with the
parameter connection on cohomology. -/
theorem affineRelativeFaceCohomologyEquiv_horizontal (n : ℕ) :
    (affineHConnection B n).Horizontal (faceHConnection B n 0)
      (affineRelativeFaceCohomologyEquiv B n).toLinearMap := by
  intro x
  let e := ordinaryRelativeHAt B n 0 n (Nat.zero_add n)
  have h : e.symm ((affineHConnection B n).deriv x) = (relativeHConnection B n 0).deriv (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (calc
      e ((relativeHConnection B n 0).deriv (e.symm x)) = (affineHConnection B n).deriv (e (e.symm x)) :=
        ordinaryRelativeHAt_horizontal B n 0 n (Nat.zero_add n) _
      _ = (affineHConnection B n).deriv x := congrArg _ (e.apply_symm_apply _)).symm
  exact (congrArg (relativeFaceCohomologyEquiv B n 0) h).trans
    (relativeFaceCohomologyEquiv_horizontal B n 0 (e.symm x))

/-- The degree-zero comparison is horizontal for the induced connections on kernels. -/
theorem relativeFaceDegreeZeroEquiv_horizontal (q : ℕ) :
    ((relativeDegreeConnection B q).restrict _ (lastD_horizontal B 0 q).ker_stable).Horizontal
      ((faceDiagConnection B 0 q).restrict _ (faceLinearD_horizontal B 0 q).ker_stable)
      (relativeFaceDegreeZeroEquiv B q).toLinearMap := by
  intro a
  exact Subtype.ext (includeLast_horizontal B 0 q a.1)

end
end BinomialPowerSums.FaceStratumCech
