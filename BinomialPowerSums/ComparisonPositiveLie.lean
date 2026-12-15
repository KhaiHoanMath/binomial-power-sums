import BinomialPowerSums.ComparisonPositiveSplitting

/-! # Lie differentiation on relative forms from an arbitrary lift

For a relative form x, differentiate its spatial lift and contract the
result by the chosen lift of the parameter derivation. The decomposition
of absolute forms gives both the graded defect and the formula on any
absolute representative.
-/

namespace BinomialPowerSums.AffineComparison

open KaehlerDifferential UniversalExterior ParameterCotangent LogBoundary
open RelativePeriodAlgebra PeriodSubquotient
open scoped ExteriorAlgebra Differential
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {A : Type} [CommRing A] [Algebra ℚ A] [Algebra K A] [IsScalarTower ℚ K A]
  (P : Derivation ℤ A A)
  (hP : ∀ r : K, P (algebraMap K A r) = algebraMap K A r′)

variable {n : ℕ}

/-- Connection on the relative exterior power attached to a parameter lift. -/
def lie (n : ℕ) : Connection K (Rel A n) where
  deriv := (normal P n).toAddMonoidHom.comp ((deRhamDifferential (A := ℚ) n).toAddMonoidHom.comp
    (spatialSection P hP n).toAddMonoidHom)
  leibniz c x := by
    let s := spatialSection P hP n
    change normal P n (deRhamDifferential n (s (c • x))) =
      c′ • x + c • normal P n (deRhamDifferential n (s x))
    have h : deRhamDifferential n (algebraMap K A c • s x) =
        algebraMap K A c • deRhamDifferential n (s x) +
          canonicalWedgeDz n (algebraMap K A c′ • projection n (s x)) :=
      LinearMap.congr_fun (absoluteScalarDefect c n) (s x)
    rw [← IsScalarTower.algebraMap_smul A c x, map_smul, h, map_add, map_smul, normal_dz P hP,
      projection_spatialSection, IsScalarTower.algebraMap_smul,
      IsScalarTower.algebraMap_smul, add_comm]

theorem lie_defect (x : Rel A n) :
    deRhamDifferential (A := ℚ) n (spatialSection P hP n x) =
      spatialSection P hP (n+1) (deRhamDifferential (A := K) n x) +
      canonicalWedgeDz n ((lie P hP n).deriv x) := by
  have he : projection (n+1) (deRhamDifferential n (spatialSection P hP n x)) =
      deRhamDifferential n (projection n (spatialSection P hP n x)) :=
    LinearMap.congr_fun (baseProjection_d (k := ℚ) («K» := K) (A := A) n) (spatialSection P hP n x)
  rw [projection_spatialSection] at he
  have h := decomposition P hP (deRhamDifferential (A := ℚ) n (spatialSection P hP n x))
  rw [he] at h
  exact h

theorem lie_d (n : ℕ) :
    (lie P hP n).Horizontal (lie P hP (n+1)) (deRhamDifferential (A := K) n) := by
  intro x
  have hc : Function.Injective (canonicalWedgeDz (A := A) (n+1)) :=
    Function.LeftInverse.injective (f := canonicalWedgeDz (A := A) (n+1))
      (g := normal P (n+1)) (fun y => normal_dz P hP y)
  apply hc
  have h : deRhamDifferential (A := ℚ) (n+1) (canonicalWedgeDz n ((lie P hP n).deriv x)) =
      -canonicalWedgeDz (n+1) (deRhamDifferential n ((lie P hP n).deriv x)) :=
    LinearMap.congr_fun (canonicalWedgeDz_d (A := A) n) ((lie P hP n).deriv x)
  have hx : deRhamDifferential (A := ℚ) (n+1)
      (deRhamDifferential n (spatialSection P hP n x)) = 0 :=
    LinearMap.congr_fun (deRhamDifferential_comp_deRhamDifferential (A := ℚ) n)
      (spatialSection P hP n x)
  have hx' : deRhamDifferential (A := K) (n+1) (deRhamDifferential n x) = 0 :=
    LinearMap.congr_fun (deRhamDifferential_comp_deRhamDifferential (A := K) n) x
  rw [lie_defect P hP x,map_add,h,lie_defect P hP (deRhamDifferential n x),hx',map_zero,
    zero_add,add_neg_eq_zero] at hx
  exact hx.symm

theorem lie_lift (x : Abs A (n+1)) :
    (lie P hP (n+1)).deriv (projection (n+1) x) =
      normal P (n+1) (deRhamDifferential (A := ℚ) (n+1) x) +
      deRhamDifferential (A := K) n (normal P n x) := by
  have h : deRhamDifferential (A := ℚ) (n+1) (canonicalWedgeDz n (normal P n x)) =
      -canonicalWedgeDz (n+1) (deRhamDifferential n (normal P n x)) :=
    LinearMap.congr_fun (canonicalWedgeDz_d (A := A) n) (normal P n x)
  have he := congrArg (deRhamDifferential (A := ℚ) (n+1)) (decomposition P hP x)
  rw [map_add,h] at he
  rw [he,map_add,map_neg,normal_dz P hP,add_assoc,neg_add_cancel,add_zero]
  rfl

end
end BinomialPowerSums.AffineComparison
