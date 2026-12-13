import BinomialPowerSums.DivisorialOrigin
import BinomialPowerSums.SimpleConstituentSerre
import BinomialPowerSums.MiddleDescentDegrees

/-! # Degrees of simple constituents in logarithmic cohomology

The actual horizontal residue maps of an SNC compactification identify
weight `w + 1` in degree `q` with degree `q - (w + 1)` on its proper
boundary intersections. We retain this degree through the finite weight
filtration and select one intersection for every simple constituent.

Thus a simple constituent of degree `q` logarithmic cohomology either
already occurs in degree `q` on the smooth proper ambient scheme, or
occurs in a strictly lower nonnegative degree on a smooth proper boundary
intersection. No residue tower or degeneration hypothesis is assumed.
-/

namespace BinomialPowerSums.DivisorialLog
open CategoryTheory AlgebraicGeometry ParameterCotangent UniversalExterior
open RelativePeriodAlgebra PeriodSubquotient
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000

variable {X : Scheme.{0}} {ι : Type} [LinearOrder ι] [Finite ι]
  (p : X ⟶ Spec (.of K)) (U : X.Opens) (D : ι → X.IdealSheafData)
  (hc : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Nonempty (ComponentChart p U V D))
  (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Nonempty (Adapted p U V))
  (hs : ∀ T : Finset ι, Smooth ((stratumIdeal D T).subschemeι ≫ p) ∧
      IsProper ((stratumIdeal D T).subschemeι ≫ p))

private theorem transported_residue {A B C : ModuleCat.{0} K}
    (g : A ⟶ B) (e : B ≅ C) (E : Connection K A) (F : Connection K C)
    (hg : E.Horizontal F (g ≫ e.hom).hom) :
    E.Horizontal (F.transport e.symm.toLinearEquiv) g.hom := by
  intro x
  have he := F.transport_horizontal e.symm.toLinearEquiv (e.hom (g x))
  change e.inv (F.deriv (e.hom (g x))) =
    (F.transport e.symm.toLinearEquiv).deriv (e.inv (e.hom (g x))) at he
  have hid (z : B) : e.inv (e.hom z) = z := ConcreteCategory.congr_hom e.hom_inv_id z
  rw [hid] at he
  exact (hid (g (E.deriv x))).symm.trans
    ((congrArg (fun a => e.inv a) (hg x)).trans he)

include hc

/-- The degree-sensitive Serre criterion for the actual logarithmic
complex: only the ambient degree and the indicated shifted
boundary degrees are required. -/
theorem log_property_in_degree [CompactSpace X] [Smooth p]
    (q : ℤ) {P : DifferentialProperty.{0,0} K} (hP : SerreClosed P)
    (hbase : P (gaussManinConnection p q))
    (hstrata : ∀ w : ℕ, ∀ T : Labels ι (w+1),
      P (@gaussManinConnection _ ((stratumIdeal D T.1).subschemeι ≫ p)
        (hs T.1).1 (q-(w+1:ℕ)))) :
    P (logConnection p U h q) := by
  let e (w : ℕ) := residueGroupIso p U D hc w q (q-(w+1:ℕ)) (by omega)
  let E (w : ℕ) := strataConnection p D hs (w+1) (q-(w+1:ℕ))
  let F (w : ℕ) := (E w).transport (e w).symm.toLinearEquiv
  have he (w : ℕ) : (weightConnection p U h q (w+1)).Horizontal (E w)
      (gradeMap p U q w ≫ (e w).hom).hom :=
    simultaneous_residue_horizontal p U D hc h hs q w (q-(w+1:ℕ)) (by omega)
  let W := horizontalWeightsOfGrades p U h q F
    (fun w => transported_residue (gradeMap p U q w) (e w) _ _ (he w))
  refine W.log_property h hP (gaussManinConnection p q)
    (regularHyperIso_horizontal p U h q) hbase ?_
  intro w
  apply hP.equiv (E w) (F w) (e w).symm.toLinearEquiv
    ((E w).transport_horizontal _)
  exact hP.family _ (hstrata w)

variable {V : Type} [AddCommGroup V] [Module K V] {G : Connection K V}

/-- Every simple constituent in logarithmic cohomology comes from the
ambient scheme in the same degree, or from one actual boundary
intersection with its precise residue shift. -/
theorem simple_log_constituent [CompactSpace X] [Smooth p]
    (q : ℤ) (hG : G.Simple) (hGlog : G.IsSubquotientOf (logConnection p U h q)) :
    G.IsSubquotientOf (gaussManinConnection p q) ∨
      ∃ (w : ℕ) (T : Labels ι (w+1)),
        G.IsSubquotientOf (@gaussManinConnection _
          ((stratumIdeal D T.1).subschemeι ≫ p) (hs T.1).1 (q-(w+1:ℕ))) := by
  by_contra! hn
  exact log_property_in_degree p U D hc h hs q hG.exclusion_serreClosed
    hn.1 hn.2 hGlog

/-- Negative residue degrees cannot contain a nonzero simple module.
Consequently the selected boundary degree is strictly smaller than `q`
and remains nonnegative. -/
theorem simple_log_constituent_nonnegative [CompactSpace X] [Smooth p]
    (q : ℕ) (hG : G.Simple)
    (hGlog : G.IsSubquotientOf (logConnection p U h (q : ℤ))) :
    G.IsSubquotientOf (gaussManinConnection p (q : ℤ)) ∨
      ∃ (w : ℕ), w < q ∧ ∃ T : Labels ι (w+1),
        G.IsSubquotientOf (@gaussManinConnection _
          ((stratumIdeal D T.1).subschemeι ≫ p) (hs T.1).1 ((q : ℤ)-(w+1:ℕ))) := by
  rcases simple_log_constituent p U D hc h hs (q : ℤ) hG hGlog with hbase | ⟨w,T,hT⟩
  · exact Or.inl hbase
  · right
    refine ⟨w, ?_, T, hT⟩
    by_contra! hn
    have hz := ModuleCat.subsingleton_of_isZero
      (MiddleDescent.negative_zero
        (sheafDeRhamComplex ((stratumIdeal D T.1).subschemeι ≫ p))
        (show (q : ℤ)-(w+1:ℕ) < 0 by omega))
    exact hG.not_subquotient_subsingleton _ hz hT

/-- If all lower-degree boundary groups exclude the simple constituent,
its realization lifts to the same degree on the specified ambient scheme. -/
theorem simple_in_ambient_of_boundary_exclusion [CompactSpace X] [Smooth p]
    (q : ℕ) (hG : G.Simple)
    (hGlog : G.IsSubquotientOf (logConnection p U h (q : ℤ)))
    (hexclude : ∀ w : ℕ, w < q → ∀ T : Labels ι (w+1),
      ¬ G.IsSubquotientOf (@gaussManinConnection _
        ((stratumIdeal D T.1).subschemeι ≫ p) (hs T.1).1 ((q : ℤ)-(w+1:ℕ)))) :
    G.IsSubquotientOf (gaussManinConnection p (q : ℤ)) := by
  rcases simple_log_constituent_nonnegative p U D hc h hs q hG hGlog with hb | ⟨w,hw,T,hT⟩
  · exact hb
  · exact (hexclude w hw T hT).elim

end
end BinomialPowerSums.DivisorialLog
