import BinomialPowerSums.CrossingResidueExtension
import BinomialPowerSums.AffineExteriorLocalization
import BinomialPowerSums.DeRhamChangeOfBaseField
import BinomialPowerSums.UniversalLogGradeDifferential

/-! # Restriction of wedges with prescribed normal factors

On a commutative square the pullback of a wedge of normal factors and
a regular form is the wedge of their pullbacks. A zero normal factor
annihilates the class, regardless of the tangent degree.
-/

namespace BinomialPowerSums.CrossingResidue
noncomputable section
open CategoryTheory KaehlerDifferential ProductLogResidue.SplitLaurent
open UniversalExterior SchemeForms LogBoundary
open scoped ExteriorAlgebra
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {K A B S T J : Type u} [Field K] [CommRing A] [CommRing B] [CommRing S] [CommRing T]
    [Algebra K A] [Algebra K B] [Algebra K S] [Algebra K T] {r q w : ℕ}

private theorem pull_prepend (g : S →ₐ[K] T) (a : Fin r → Ω[S⁄K])
    (x : ⋀[S]^q Ω[S⁄K]) :
    pullForm g (r+q) (prepend S a q x) =
      prepend T (pullOne g ∘ a) q (pullForm g q x) := by
  let := g.toRingHom.toAlgebra
  have : IsScalarTower K S T := IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  have h : (exteriorPullback K S T (r+q)).comp (prepend S a q) =
      ((prepend T (pullOne g ∘ a) q).restrictScalars S).comp (exteriorPullback K S T q) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change exteriorPullback K S T (r+q) (prepend S a q (exteriorPower.ιMulti S q v)) =
      prepend T (pullOne g ∘ a) q (exteriorPullback K S T q (exteriorPower.ιMulti S q v))
    rw [prepend_wedge, exteriorPullback_wedge, exteriorPullback_wedge, prepend_wedge]
    apply congrArg (exteriorPower.ιMulti T (r+q))
    funext i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left, Fin.append_left]; rfl
    | right i => rw [Fin.append_right, Fin.append_right]
  exact LinearMap.congr_fun h x

private theorem pull_comp (g : A →ₐ[K] S) (s : S →ₐ[K] T) (x : ⋀[A]^q Ω[A⁄K]) :
    pullForm s q (pullForm g q x) = pullForm (s.comp g) q x :=
  by
    suffices h : (pullForm s q).comp (pullForm g q) = pullForm (s.comp g) q from
      LinearMap.congr_fun h x
    apply LinearMap.toAddMonoidHom_injective
    apply ext_on_exact_generators
    intro c v
    change pullForm s q (pullForm g q (c • exactWedge K v)) =
      pullForm (s.comp g) q (c • exactWedge K v)
    rw [pull_exactWedge, pull_exactWedge, pull_exactWedge]
    rfl

variable [Algebra A S] [IsScalarTower K A S]

/-- Restricting a normal-first wedge along a square of rings. -/
theorem pull_normalWedge [Algebra B T] [IsScalarTower K B T]
    (f : A →ₐ[K] B) (g : S →ₐ[K] T)
    (h : (IsScalarTower.toAlgHom K B T).comp f = g.comp (IsScalarTower.toAlgHom K A S))
    (a : Fin r → Ω[S⁄K]) (x : ⋀[A]^q Ω[A⁄K]) :
    pullForm g (r+q) (normalWedge a q x) =
      normalWedge (pullOne g ∘ a) q (pullForm f q x) := by
  change pullForm g (r+q) (prepend S a q ((exteriorPullback K A S q).restrictScalars K x)) =
    prepend T (pullOne g ∘ a) q ((exteriorPullback K B T q).restrictScalars K (pullForm f q x))
  rw [← pullForm_algebraMap, ← pullForm_algebraMap, pull_prepend, pull_comp, pull_comp, h]

variable (u : J → Sˣ) (a : Fin (w+1) → Ω[S⁄K]) (ha : ∀ i, a i ∈ logOne (A:=A) u)

/-- The same normal extension class in the quotient over the base field. -/
def normalClassK (q : ℕ) :
    (⋀[A]^q Ω[A⁄K]) →ₗ[K] weightGraded (K:=K) (A:=A) u (w+1+q) w :=
  (gradeProjection (K:=K) (A:=A) u (w+1+q) w).comp
    (((normalWedge (A:=A) a q).restrictScalars K).codRestrict _ (normalWedge_mem u a ha))

theorem normalClassK_apply (x : ⋀[A]^q Ω[A⁄K]) :
    normalClassK u a ha q x = normalClass u a ha q x := rfl

theorem normalClassK_zero (i : Fin (w+1)) (hi : a i = 0) (x : ⋀[A]^q Ω[A⁄K]) :
    normalClassK u a ha q x = 0 := by
  have hz : normalWedge (A:=A) a q = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change normalWedge a q (exteriorPower.ιMulti A q v) = 0
    rw [normalWedge_wedge]
    apply (exteriorPower.ιMulti S (w+1+q)).map_coord_zero (i := Fin.castAdd q i)
    rw [Fin.append_left, hi]
  unfold normalClassK
  rw [LinearMap.comp_apply, ← (gradeProjection (K:=K) (A:=A) u (w+1+q) w).map_zero]
  exact congrArg (gradeProjection (K:=K) (A:=A) u (w+1+q) w) (Subtype.ext (LinearMap.congr_fun hz x))

end
end BinomialPowerSums.CrossingResidue
