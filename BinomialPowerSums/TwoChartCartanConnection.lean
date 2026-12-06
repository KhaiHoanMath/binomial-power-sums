import BinomialPowerSums.RelativeGeometricFiltration
import Mathlib.RingTheory.Kaehler.Basic

/-! # The parameter connection on the two-chart Čech–de Rham complex of a curve

Let the two charts be copies of Spec A, with overlap Spec B. A degree-one
cocycle consists of two regular forms and an overlap function f whose
differential is their difference. Independent lifts of the base derivation
to the charts differ on the overlap by a relative vector field. Contraction
with this difference corrects the derivative of f. The correction makes the
Čech differential horizontal, descends to cohomology, and changes by a
coboundary when the lifts are changed.
-/
namespace BinomialPowerSums.TwoChartCartan
open PeriodSubquotient KaehlerDifferential
open scoped KaehlerDifferential Differential
noncomputable section
variable {K A B : Type*} [Field K] [Differential K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]

/-- Pullback of relative one-forms to an affine chart intersection. -/
def pull (f : A →ₐ[K] B) : Ω[A⁄K] →ₗ[K] Ω[B⁄K] :=
  letI := f.toAlgebra
  letI := IsScalarTower.of_algebraMap_eq' (R:=K) (S:=A) (A:=B) f.comp_algebraMap.symm
  (map K K A B).restrictScalars K

omit [Differential K] in
@[simp] theorem pull_D (f : A →ₐ[K] B) (a : A) : pull f (D K A a)=D K B (f a) := by
  let := f.toAlgebra
  let := IsScalarTower.of_algebraMap_eq' (R:=K) (S:=A) (A:=B) f.comp_algebraMap.symm
  exact map_D K K A B a

/-- Contraction of a relative vector field along the chart inclusion. -/
def contract (f : A →ₐ[K] B)
    (v : letI := f.toAlgebra; Derivation K A B) : Ω[A⁄K] →ₗ[K] B :=
  letI := f.toAlgebra
  letI := IsScalarTower.of_algebraMap_eq' (R:=K) (S:=A) (A:=B) f.comp_algebraMap.symm
  v.liftKaehlerDifferential.restrictScalars K

variable (l r : A →ₐ[K] B)
abbrev C₁ (K A B : Type*) [Field K] [CommRing A] [CommRing B] [Algebra K A] :=
  Ω[A⁄K] × (Ω[A⁄K] × B)

def boundary : A × A →ₗ[K] C₁ K A B where
  toFun z := (D K A z.1,D K A z.2,r z.2-l z.1)
  map_add' _ _ := by simp; abel
  map_smul' _ _ := by simp [smul_sub]

def coboundary : C₁ K A B →ₗ[K] Ω[B⁄K] where
  toFun z := pull r z.2.1-pull l z.1-D K B z.2.2
  map_add' _ _ := by simp; abel
  map_smul' _ _ := by simp [smul_sub]

omit [Differential K] in
@[simp] theorem coboundary_boundary (z : A × A) : coboundary l r (boundary l r z)=0 := by
  change pull r (D K A z.2)-pull l (D K A z.1)-D K B (r z.2-l z.1) = 0
  rw [pull_D,pull_D,map_sub,sub_self]

abbrev H₁ := (LinearMap.ker (coboundary l r)) ⧸ boundariesInCycles (boundary l r) (coboundary l r)

/-- The local Cartan identities. The contraction is along the second chart,
with values in functions on the overlap. All conditions concern functions
and one-forms before taking cohomology. -/
structure Lifts where
  leftFun : Connection K A
  rightFun : Connection K A
  leftForm : Connection K Ω[A⁄K]
  rightForm : Connection K Ω[A⁄K]
  overlapFun : Connection K B
  overlapForm : Connection K Ω[B⁄K]
  contraction : Ω[A⁄K] →ₗ[K] B
  leftD : leftFun.Horizontal leftForm (D K A).toLinearMap
  rightD : rightFun.Horizontal rightForm (D K A).toLinearMap
  overlapD : overlapFun.Horizontal overlapForm (D K B).toLinearMap
  leftRestrictFun : leftFun.Horizontal overlapFun l.toLinearMap
  rightRestrictFun (a : A) : r (rightFun.deriv a) = overlapFun.deriv (r a) + contraction (D K A a)
  leftRestrictForm : leftForm.Horizontal overlapForm (pull l)
  rightRestrictForm (w : Ω[A⁄K]) :
    pull r (rightForm.deriv w) = overlapForm.deriv (pull r w) + D K B (contraction w)

variable {l r}
namespace Lifts
variable (T : Lifts l r)

def degreeZero : Connection K (A × A) where
  deriv := T.leftFun.deriv.prodMap T.rightFun.deriv
  leibniz a z := Prod.ext (T.leftFun.leibniz a z.1) (T.rightFun.leibniz a z.2)

/-- Lie differentiation on the charts and its contraction correction on the overlap. -/
def degreeOne : Connection K (C₁ K A B) where
  deriv :=
    { toFun := fun z => (T.leftForm.deriv z.1,T.rightForm.deriv z.2.1,
          T.overlapFun.deriv z.2.2+T.contraction z.2.1)
      map_zero' := by simp
      map_add' := by intro a b; simp; abel }
  leibniz a z := by
    refine Prod.ext (T.leftForm.leibniz a z.1) (Prod.ext (T.rightForm.leibniz a z.2.1) ?_)
    change T.overlapFun.deriv (a • z.2.2) + T.contraction (a • z.2.1) = _
    rw [T.overlapFun.leibniz,map_smul]
    change _ = a′ • z.2.2 + a • (T.overlapFun.deriv z.2.2+T.contraction z.2.1)
    rw [smul_add,add_assoc]

theorem boundary_horizontal : T.degreeZero.Horizontal T.degreeOne (boundary l r) := by
  rintro ⟨a,b⟩
  refine Prod.ext (T.leftD a) (Prod.ext (T.rightD b) ?_)
  change r (T.rightFun.deriv b) - l (T.leftFun.deriv a) =
      T.overlapFun.deriv (r b-l a) + T.contraction (D K A b)
  have h := T.leftRestrictFun a
  change l (T.leftFun.deriv a) = T.overlapFun.deriv (l a) at h
  rw [T.rightRestrictFun,h,map_sub]
  abel

theorem coboundary_horizontal : T.degreeOne.Horizontal T.overlapForm (coboundary l r) := by
  rintro ⟨v,w,f⟩
  change pull r (T.rightForm.deriv w) - pull l (T.leftForm.deriv v) -
    D K B (T.overlapFun.deriv f+T.contraction w) =
      T.overlapForm.deriv (pull r w-pull l v-D K B f)
  have h := T.overlapD f
  change D K B (T.overlapFun.deriv f) = T.overlapForm.deriv (D K B f) at h
  rw [T.rightRestrictForm,T.leftRestrictForm v,map_add,h,map_sub,map_sub]
  abel

/-- The induced parameter connection on Čech–de Rham H¹. -/
def connection : Connection K (H₁ l r) :=
  cohomologyConnection T.degreeZero T.degreeOne T.overlapForm (boundary l r)
    (coboundary l r) T.boundary_horizontal T.coboundary_horizontal

end Lifts

/-- A change of chart lifts is given by contractions with their vertical
differences. These are identities on affine forms and functions. -/
structure Change (T S : Lifts l r) where
  left : Ω[A⁄K] →ₗ[K] A
  right : Ω[A⁄K] →ₗ[K] A
  overlap : Ω[B⁄K] →ₗ[K] B
  leftCartan (w) : S.leftForm.deriv w-T.leftForm.deriv w = D K A (left w)
  rightCartan (w) : S.rightForm.deriv w-T.rightForm.deriv w = D K A (right w)
  overlapCartan (f) : S.overlapFun.deriv f-T.overlapFun.deriv f = overlap (D K B f)
  leftRestrict (w) : overlap (pull l w) = l (left w)
  difference (w) : S.contraction w-T.contraction w = r (right w)-overlap (pull r w)

variable (T S : Lifts l r) (E : Change T S)

/-- On each cocycle changing the lifts adds the explicit boundary of the
two contractions of its chart forms. -/
theorem change_boundary (z : LinearMap.ker (coboundary l r)) :
    S.degreeOne.deriv z.val - T.degreeOne.deriv z.val =
      boundary l r (E.left z.val.1,E.right z.val.2.1) := by
  obtain ⟨⟨v,w,f⟩,hz⟩ := z
  change pull r w - pull l v - D K B f = 0 at hz
  have he := congrArg E.overlap (sub_eq_zero.mp hz)
  rw [map_sub,E.leftRestrict] at he
  refine Prod.ext (E.leftCartan v) (Prod.ext (E.rightCartan w) ?_)
  change (S.overlapFun.deriv f+S.contraction w) - (T.overlapFun.deriv f+T.contraction w) =
    r (E.right w)-l (E.left v)
  calc
    _ = (S.overlapFun.deriv f-T.overlapFun.deriv f) + (S.contraction w-T.contraction w) := by abel
    _ = E.overlap (D K B f) + (r (E.right w)-E.overlap (pull r w)) := by rw [E.overlapCartan,E.difference]
    _ = _ := by rw [← he]; abel

include E in
theorem connection_independent (u : H₁ l r) : S.connection.deriv u = T.connection.deriv u := by
  obtain ⟨z,rfl⟩ := Submodule.mkQ_surjective (boundariesInCycles (boundary l r) (coboundary l r)) u
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  apply (Submodule.Quotient.eq _).mpr
  change ∃ v, boundary l r v = S.degreeOne.deriv z.val - T.degreeOne.deriv z.val
  exact ⟨_,(change_boundary T S E z).symm⟩

/-- Restrict a Čech class to the first chart by forgetting its other two components. -/
def restrictLeft : H₁ l r →ₗ[K] (Ω[A⁄K] ⧸ (D K A).toLinearMap.range) := by
  let φ := (D K A).toLinearMap.range.mkQ.comp ((LinearMap.fst K _ _).comp (LinearMap.ker (coboundary l r)).subtype)
  refine (boundariesInCycles (boundary l r) (coboundary l r)).liftQ φ ?_
  intro z hz
  obtain ⟨v,hv⟩ := hz
  change φ z = 0
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨v.1,congrArg Prod.fst hv⟩

theorem restrictLeft_horizontal :
    T.connection.Horizontal (T.leftForm.quotient _ T.leftD.range_stable) (restrictLeft (l:=l) (r:=r)) := by
  intro u
  obtain ⟨z,rfl⟩ := Submodule.mkQ_surjective (boundariesInCycles (boundary l r) (coboundary l r)) u
  rfl

end
end BinomialPowerSums.TwoChartCartan
