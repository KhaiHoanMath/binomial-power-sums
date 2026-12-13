import BinomialPowerSums.DivisorialRingConnection
import BinomialPowerSums.DivisorialRingComparison
import BinomialPowerSums.DivisorialRingExact
import BinomialPowerSums.DivisorialFiltrationCohomology

/-! # The pole filtration and its Gauss–Manin connections

Transport the canonical Katz–Oda connections from the model on rings
of sections to the intrinsic logarithmic complexes. All transitions,
the maps to the full complex, and the identification of weight zero
with ordinary de Rham cohomology are horizontal.
-/

namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry TopologicalSpace UniversalExterior SchemeForms
open RelativePeriodAlgebra PeriodSubquotient VectorSheafScalars ParameterCotangent
open RingComplex
open scoped Differential
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private def isoTransport {M N : ModuleCat.{0} K} (D : Connection K M) (e : M ≅ N) :
    Connection K N where
  deriv := e.hom.hom.toAddMonoidHom.comp (D.deriv.comp e.inv.hom.toAddMonoidHom)
  leibniz a y := by
    change e.hom.hom (D.deriv (e.inv.hom (a • y))) = a′ • y + a • e.hom.hom (D.deriv (e.inv.hom y))
    rw [map_smul, D.leibniz, map_add, map_smul, map_smul]
    have he : e.hom.hom (e.inv.hom y) = y := ConcreteCategory.congr_hom e.inv_hom_id y
    rw [he]

private theorem transport_horizontal {M N : ModuleCat.{0} K} (D : Connection K M) (e : M ≅ N) :
    D.Horizontal (isoTransport D e) e.hom.hom := by
  intro x
  change e.hom.hom (D.deriv x) = e.hom.hom (D.deriv (e.inv.hom (e.hom.hom x)))
  have he : e.inv.hom (e.hom.hom x) = x := ConcreteCategory.congr_hom e.hom_inv_id x
  rw [he]

private theorem horizontal_transport {M M' N N' : ModuleCat.{0} K}
    (e : M ≅ M') (i : N ≅ N') (f : M ⟶ N) (g : M' ⟶ N')
    (D : Connection K M) (E : Connection K N) (hf : D.Horizontal E f.hom)
    (h : f ≫ i.hom = e.hom ≫ g) :
    (isoTransport D e).Horizontal (isoTransport E i) g.hom := by
  intro y
  obtain ⟨x,rfl⟩ := e.toLinearEquiv.surjective y
  have hs (x : M) : g.hom (e.hom x) = i.hom (f.hom x) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h.symm) x
  have hd : (isoTransport D e).deriv (e.hom x) = e.hom (D.deriv x) :=
    (transport_horizontal D e x).symm
  change g.hom ((isoTransport D e).deriv (e.hom x)) =
    (isoTransport E i).deriv (g.hom (e.hom x))
  rw [hd, hs, hs, hf]
  exact transport_horizontal E i (f.hom x)

variable {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) (U : Opens X)
  (h : ∀ x : X, ∃ V : Opens X, x ∈ V ∧ Nonempty (Adapted p U V)) (q : ℤ)

private abbrev H := hyperFunctor K (TopCat.of X) q

/-- The connection on cohomology of the ring model at a pole bound. -/
def ringConnection (b : Option ℕ) :
    Connection K (hypercohomology (sheafComplex (regularAlgebras p) U b) q) :=
  connectionOfExact (regularAlgebras p) U b (sequence_shortExact p U b h) q

/-- Gauss–Manin on each term of the intrinsic filtration. -/
def weightConnection (w : ℕ) : Connection K (hypercohomology (weightComplex p U w) q) :=
  isoTransport (ringConnection p U h q (some w)) ((H (X := X) q).mapIso (weightIso p U h w))

/-- Gauss–Manin on the full logarithmic de Rham complex. -/
def logConnection : Connection K (hypercohomology (logarithmicComplex p U) q) :=
  isoTransport (ringConnection p U h q none) ((H (X := X) q).mapIso (fullIso p U h))

theorem weightIso_horizontal (w : ℕ) :
    (ringConnection p U h q (some w)).Horizontal (weightConnection p U h q w)
      (hyperMap (weightIso p U h w).hom q).hom :=
  transport_horizontal (ringConnection p U h q (some w)) ((H (X := X) q).mapIso (weightIso p U h w))

theorem fullIso_horizontal :
    (ringConnection p U h q none).Horizontal (logConnection p U h q)
      (hyperMap (fullIso p U h).hom q).hom :=
  transport_horizontal (ringConnection p U h q none) ((H (X := X) q).mapIso (fullIso p U h))

/-- Change of pole bound induces a horizontal morphism. -/
theorem transition_horizontal {v w : ℕ} (hvw : v ≤ w) :
    (weightConnection p U h q v).Horizontal (weightConnection p U h q w)
      (hyperMap (transition p U hvw) q).hom := by
  let F := H (X := X) q
  refine horizontal_transport (F.mapIso (weightIso p U h v)) (F.mapIso (weightIso p U h w))
    (F.map (sheafIncrease (regularAlgebras p) U (below_weight hvw)))
    (F.map (transition p U hvw)) (ringConnection p U h q (some v))
    (ringConnection p U h q (some w))
    (increase_horizontal (regularAlgebras p) U (below_weight hvw)
      (sequence_shortExact p U _ h) (sequence_shortExact p U _ h) q) ?_
  have hh := congrArg F.map (weightIso_transition p U h hvw)
  rw [F.map_comp, F.map_comp] at hh
  exact hh

/-- The actual step map in the pole filtration is horizontal. -/
theorem stepMap_horizontal (w : ℕ) :
    (weightConnection p U h q w).Horizontal (weightConnection p U h q (w+1))
      (stepMap p U q w).hom :=
  transition_horizontal p U h q (Nat.le_succ w)

/-- All inclusions into the entire logarithmic complex are horizontal. -/
theorem weightMap_horizontal (w : ℕ) :
    (weightConnection p U h q w).Horizontal (logConnection p U h q) (weightMap p U q w).hom := by
  let F := H (X := X) q
  refine horizontal_transport (F.mapIso (weightIso p U h w)) (F.mapIso (fullIso p U h))
    (F.map (sheafIncrease (regularAlgebras p) U (below_full (some w))))
    (F.map (weightToLog p U w)) (ringConnection p U h q (some w)) (ringConnection p U h q none)
    (increase_horizontal (regularAlgebras p) U (below_full (some w))
      (sequence_shortExact p U _ h) (sequence_shortExact p U _ h) q) ?_
  have hh := congrArg F.map (weightIso_full p U h w)
  rw [F.map_comp, F.map_comp] at hh
  exact hh

/-- The weight-zero identification respects the Gauss–Manin connection
constructed on the ordinary de Rham hypercohomology of the ambient
smooth scheme. -/
theorem regularHyperIso_horizontal [Smooth p] :
    (gaussManinConnection p q).Horizontal (weightConnection p U h q 0)
      (regularHyperIso p U q h).hom.hom := by
  let F := H (X := X) q
  let f := F.map (regularHom (regularAlgebras p) U (some 0))
  let g := F.map (weightIso p U h 0).hom
  have hf : (gaussManinConnection p q).Horizontal (ringConnection p U h q (some 0)) f.hom :=
    regular_horizontal (regularAlgebras p) U (some 0) (katzOdaSequence_shortExact p)
      (sequence_shortExact p U _ h) q
  have hg : (ringConnection p U h q (some 0)).Horizontal (weightConnection p U h q 0) g.hom :=
    weightIso_horizontal p U h q 0
  have hfg : f ≫ g = (regularHyperIso p U q h).hom := by
    have hh := congrArg F.map (regularHom_weightIso p U h)
    rw [F.map_comp] at hh
    exact hh
  rw [← hfg]
  intro x
  exact (congrArg g.hom (hf x)).trans (hg (f.hom x))

/-- To equip the filtration with horizontal connections it remains to
give the connections on the graded quotients and to prove that their
projections are horizontal. -/
def horizontalWeightsOfGrades
    (grade : ∀ w, Connection K (hypercohomology (gradedSheafComplex p U w) q))
    (project : ∀ w, (weightConnection p U h q (w+1)).Horizontal (grade w) (gradeMap p U q w).hom) :
    HorizontalWeights p U q (logConnection p U h q) where
  weight := weightConnection p U h q
  grade := grade
  step := stepMap_horizontal p U h q
  project := project
  includeWeight := weightMap_horizontal p U h q

end
end BinomialPowerSums.DivisorialLog
