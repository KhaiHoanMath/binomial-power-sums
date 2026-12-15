import BinomialPowerSums.ComparisonDescentCover
import BinomialPowerSums.ComparisonPositiveStandard

/-!
# Detecting simple constituents on an actual standard smooth cover

The restriction maps are the maps on hypercohomology and are horizontal
in every degree. A simple constituent either occurs on one standard smooth
chart or is a subquotient of the common kernel. This remains true when the
ambient cohomology is infinite dimensional.
-/

namespace BinomialPowerSums.AffineComparison
open CategoryTheory AlgebraicGeometry UniversalExterior ParameterCotangent
open RelativePeriodAlgebra PeriodSubquotient MiddleDescent TopologicalSpace
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option maxRecDepth 5000

attribute [local instance] standard_smooth
variable {V : Type} [AddCommGroup V] [Module K V] {G : Connection K V}
  {X : Scheme.{0}} {p : X ⟶ Spec (.of K)}

abbrev Coh {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) (d : ℤ) :=
  DivisorialLog.hypercohomology (sheafDeRhamComplex p) d

/-- Occurrence in the intrinsic Gauss–Manin cohomology of an integral
standard smooth affine scheme. -/
def ChartOccurrence (G : Connection K V) (d : ℤ) :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (_ : Algebra.IsStandardSmooth K A) (_ : IsDomain A),
    G.IsSubquotientOf (gaussManinConnection (structureMap A) d)

variable [Smooth p] {d : ℤ}

theorem Chart.horizontal (C : Chart p) (d : ℤ) :
    (gaussManinConnection p d).Horizontal (gaussManinConnection (C.j ≫ p) d)
      (restriction C.j p d) := by
  let : Algebra K C.A := (Spec.preimage (C.j ≫ p)).hom.toAlgebra
  exact affine_horizontal C.A p C.j (Spec.map_preimage _).symm d

theorem Chart.occurrence (C : Chart p)
    (h : G.IsSubquotientOf (gaussManinConnection (C.j ≫ p) d)) : ChartOccurrence G d := by
  let : Algebra K C.A := (Spec.preimage (C.j ≫ p)).hom.toAlgebra
  have : Algebra.IsStandardSmooth K C.A := C.standard
  refine ⟨C.A,inferInstance,inferInstance,this,C.domain,?_⟩
  have transfer (g : Spec C.A ⟶ Spec (.of K)) [Smooth g] (he : g = structureMap C.A)
      (h' : G.IsSubquotientOf (gaussManinConnection g d)) :
      G.IsSubquotientOf (gaussManinConnection (structureMap C.A) d) := by
    subst g
    exact h'
  exact transfer _ (Spec.map_preimage _).symm h

variable {I : Type} (C : I → Chart p)

def restrictions (d : ℤ) : Coh p d →ₗ[K] (∀ i, Coh ((C i).j ≫ p) d) :=
  LinearMap.pi fun i => restriction (C i).j p d

theorem restrictions_horizontal (d : ℤ) :
    (gaussManinConnection p d).Horizontal
      (Connection.family fun i => gaussManinConnection ((C i).j ≫ p) d) (restrictions C d) :=
  fun x => funext fun i => (C i).horizontal d x

/-- Horizontal kernel of the simultaneous restrictions in degree d. -/
def invisible (d : ℤ) : Connection K (LinearMap.ker (restrictions C d)) :=
  (gaussManinConnection p d).restrict _ (restrictions_horizontal C d).ker_stable

theorem chart_or_kernel [Finite I] (hG : G.Simple)
    (h : G.IsSubquotientOf (gaussManinConnection p d)) :
    ChartOccurrence G d ∨ G.IsSubquotientOf (invisible C d) := by
  have hr := restrictions_horizontal C d
  rcases hG.of_exact h _ _ ((gaussManinConnection p d).horizontal_restrict _
    hr.ker_stable) hr (Submodule.range_subtype _) with h|h
  · exact .inr h
  obtain ⟨i,hi⟩ := hG.of_family _ h
  exact .inl ((C i).occurrence hi)

omit [Smooth p] in
theorem invisible_zero (hc : ⨆ i, (C i).j.opensRange = ⊤) :
    Subsingleton (LinearMap.ker (restrictions C 0)) := by
  have hz (x : LinearMap.ker (restrictions C 0)) : x.val = 0 :=
    jointly_injective p (fun i => (C i).j) hc x.val (congrFun x.prop)
  exact ⟨fun a b => Subtype.ext ((hz a).trans (hz b).symm)⟩

theorem chart_zero [QuasiCompact p] (hG : G.Simple)
    (h : G.IsSubquotientOf (gaussManinConnection p 0)) : ChartOccurrence G 0 := by
  obtain ⟨I,_,C,hC⟩ := finite_charts p
  exact (chart_or_kernel C hG h).resolve_right
    (hG.not_subquotient_subsingleton (invisible C 0) (invisible_zero C hC))

end
end BinomialPowerSums.AffineComparison
