import BinomialPowerSums.SeedRamifiedMiddle
import BinomialPowerSums.SeedPropagationSeeds
import BinomialPowerSums.DivisorialMiddleDegree

/-! # A proper-only comparison for compactifications and boundary strata

For the projective assertion of Proposition 11.3 and for logarithmic
models admitting a smooth proper compactification, the comparison can
be restricted to smooth proper varieties. The horizontal weight
filtration selects one proper stratum for a simple constituent. A
lower-dimensional stratum would violate the local residue bound.

This avoids imposing any bound on extensions of the separate weight
pieces. It does not assert the existence of a logarithmic comparison
for an arbitrary smooth variety.
-/

namespace BinomialPowerSums.GeometricObstruction.Ramified

open PeriodSubquotient DifferentialBound DifferentialEquation HarmonicPeriods
open AlgebraicGeometry CategoryTheory RelativePeriodAlgebra ParameterCotangent DivisorialLog
open UniversalExterior ProjectivePolynomialChart
open scoped RatFunc PowerSeries
noncomputable section
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
local notation "QK" => RatFunc ℚ

variable {V : Type} [AddCommGroup V] [Module QK V] {G : Connection QK V}
  {j q r μ : ℕ} {u : ℕ → ℚ} {M : Fin (μ+1) → QK}

/-- Occurrence in smooth proper cohomology in a prescribed degree. -/
def ProperDegree (j : ℕ) (G : Connection QK V) : Prop :=
  ∃ (X : Scheme.{0}) (p : X ⟶ Spec (.of QK)) (hs : Smooth p), IsProper p ∧
    G.IsSubquotientOf (@gaussManinConnection X p hs j)

theorem proper_of_projective (h : ProjectiveDegree j G) : ProperDegree j G := by
  obtain ⟨X,p,hs,n,i,hi,hp,hG⟩ := h
  have : IsProper p := by rw [← hp]; infer_instance
  exact ⟨X,p,hs,inferInstance,hG⟩

/-- The proper-only local bound in smaller positive degrees. -/
def ProperFrameBelow (q : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j < q → ∀ (X : Scheme.{0}) (p : X ⟶ Spec (.of QK))
    [Smooth p] [IsProper p], HasFrame (gaussManinConnection p j) (j+1)

theorem FrameBoundBelow.proper (h : FrameBoundBelow q) : ProperFrameBelow q :=
  fun j hj hjq X p _ _ => h j hj hjq X p

/-- Actual logarithmic model with a proper ambient variety and smooth
proper boundary intersections. -/
def LogDegree (j : ℕ) (G : Connection QK V) : Prop :=
  ∃ (X : Scheme.{0}) (p : X ⟶ Spec (.of QK)) (_ : Smooth p) (_ : IsProper p)
    (_ : CompactSpace X) (ι : Type) (_ : LinearOrder ι) (_ : Finite ι)
    (U : X.Opens) (D : ι → X.IdealSheafData)
    (_ : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧ Nonempty (ComponentChart p U W D))
    (h : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧ Nonempty (Adapted p U W))
    (_ : ∀ T : Finset ι, Smooth ((stratumIdeal D T).subschemeι ≫ p) ∧
      IsProper ((stratumIdeal D T).subschemeι ≫ p)),
    G.IsSubquotientOf (logConnection p U h (j : ℤ))

/-- A simple constituent already occurs on one proper stratum. -/
theorem LogDegree.proper (h : LogDegree j G) (hg : G.Simple) :
    ∃ k ≤ j, ProperDegree k G := by
  obtain ⟨X,p,hs,hp,hc,ι,hι,hf,U,D,hchart,ha,hstr,hlog⟩ := h
  rcases simple_log_constituent_nonnegative p U D hchart ha hstr j hg hlog with
    hbase | ⟨w,hw,T,hT⟩
  · exact ⟨j,le_rfl,X,p,hs,hp,hbase⟩
  · refine ⟨j-(w+1),by omega,_,_,(hstr T.1).1,(hstr T.1).2,?_⟩
    rw [Int.ofNat_sub (by omega)]
    exact hT

local notation "seedModule" => (scalarOperatorConnection (differentialCoefficients M))
variable (hr : 2 ≤ r)
  (hu : u ∈ ({fun k => (ordinary r k : ℚ), fun k => (alternating r k : ℚ)} :
    Set (ℕ → ℚ)))
  (hμ : IsLeast {j | HasRationalOrderAtMost j (PowerSeries.mk u)} μ)
  (hM : RationalOperatorAnnihilates M (PowerSeries.mk u)) (hl : M (Fin.last μ) ≠ 0)

include hr hu hμ hM hl

private theorem seed_simple : (seedModule).Simple := by
  apply SeedPropagation.minimal_operator_simple hμ _ hM hl
  rcases Set.mem_insert_iff.mp hu with rfl|h
  · exact SeedPropagation.ordinary_simple r hr
  · obtain rfl := Set.mem_singleton_iff.mp h
    exact SeedPropagation.alternating_simple r hr

theorem proper_degree_lower (hb : ProperFrameBelow (r-2)) (hj : ProperDegree j seedModule) :
    r-2 ≤ j := by
  by_contra! hlt
  obtain ⟨X,p,hs,hp,hsub⟩ := hj
  have hpos := MiddleDescent.positive_degree (r := r) (by omega) hu hμ hM hl
    (j := j) ⟨X,p,hs,inferInstance,inferInstance,hsub⟩
  have hres := (hb j hpos hlt X p).residueBound
  have hsize : r-1 ≤ j+1 := by
    rcases Set.mem_insert_iff.mp hu with rfl|h
    · exact ordinary_residue_lower_bound hr hres hM hsub
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact alternating_residue_lower_bound hr hres hM hsub
  omega

theorem log_degree_lower (hb : ProperFrameBelow (r-2)) (hj : LogDegree j seedModule) :
    r-2 ≤ j := by
  obtain ⟨_,hk,hreal⟩ := hj.proper (seed_simple hr hu hμ hM hl)
  exact (proper_degree_lower hr hu hμ hM hl hb hreal).trans hk

/-- The sharp degree among all proper and logarithmic models needs only
the proper local theorem, together with the projective upper bound. -/
theorem seed_sharp_of_proper_bound (hb : ProperFrameBelow (r-2))
    (hp : ProjectiveDegreeAtMost (r-2) seedModule) :
    ProjectiveDegree (r-2) seedModule ∧
      IsLeast {j | ProperDegree j seedModule ∨ LogDegree j seedModule} (r-2) := by
  obtain ⟨k,hk,hreal⟩ := hp.projective
  have hEq := le_antisymm hk
    (proper_degree_lower hr hu hμ hM hl hb (proper_of_projective hreal))
  rw [hEq] at hreal
  refine ⟨hreal,Or.inl (proper_of_projective hreal),fun j hj => ?_⟩
  exact Or.elim hj (proper_degree_lower hr hu hμ hM hl hb)
    (log_degree_lower hr hu hμ hM hl hb)

/-- Removing the boundary on the specified compactification uses only
the proper monodromy bound on the smaller degrees. -/
theorem seed_in_ambient_of_proper_bound (hb : ProperFrameBelow (r-2))
    {X : Scheme.{0}} [CompactSpace X] (p : X ⟶ Spec (.of QK)) [Smooth p]
    {ι : Type} [LinearOrder ι] [Finite ι] (U : X.Opens) (D : ι → X.IdealSheafData)
    (hc : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧ Nonempty (ComponentChart p U W D))
    (h : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧ Nonempty (Adapted p U W))
    (hs : ∀ T : Finset ι, Smooth ((stratumIdeal D T).subschemeι ≫ p) ∧
      IsProper ((stratumIdeal D T).subschemeι ≫ p))
    (hlog : (seedModule).IsSubquotientOf (logConnection p U h ((r-2 : ℕ) : ℤ))) :
    (seedModule).IsSubquotientOf (gaussManinConnection p ((r-2 : ℕ) : ℤ)) := by
  apply simple_in_ambient_of_boundary_exclusion p U D hc h hs (r-2)
    (seed_simple hr hu hμ hM hl) hlog
  intro w hw T hT
  have hdeg : ProperDegree (r-2-(w+1)) seedModule := by
    refine ⟨_,_,(hs T.1).1,(hs T.1).2,?_⟩
    rw [Int.ofNat_sub (by omega)]
    exact hT
  have := proper_degree_lower hr hu hμ hM hl hb hdeg
  omega

end
end BinomialPowerSums.GeometricObstruction.Ramified
