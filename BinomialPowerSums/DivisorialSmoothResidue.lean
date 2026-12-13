import BinomialPowerSums.DivisorialMiddleDegree

/-! # Degree-sensitive residue without properness

The residue comparison and its Katz–Oda horizontality only require
smoothness of the actual intersections.  Properness enters later, when
one claims a realization by proper cohomology.  This version applies to
the original affine torus and its smooth polar hypersurface.
-/

namespace BinomialPowerSums.DivisorialLog.SmoothBoundary
open CategoryTheory AlgebraicGeometry ParameterCotangent UniversalExterior
open RelativePeriodAlgebra PeriodSubquotient
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000

variable {X : Scheme.{0}} {ι : Type} [LinearOrder ι] [Finite ι]
  (p : X ⟶ Spec (.of K)) (U : X.Opens) (D : ι → X.IdealSheafData)
  (hc : ∀ x : X, ∃ V : X.Opens, x∈V ∧ Nonempty (ComponentChart p U V D))
  (h : ∀ x : X, ∃ V : X.Opens, x∈V ∧ Nonempty (Adapted p U V))
  (hs : ∀ T : Finset ι, Smooth ((stratumIdeal D T).subschemeι≫p))

/-- Connections on actual smooth intersections, without a properness assumption. -/
def strataConnection (w : ℕ) (r : ℤ) : Connection K (strataGroups p D w r) :=
  Connection.family fun T : Labels ι w =>
    let _ := hs T.1
    gaussManinConnection ((stratumIdeal D T.1).subschemeι≫p) r

/-- Simultaneous residue is horizontal for arbitrary smooth intersections. -/
theorem residue_horizontal (q : ℤ) (w : ℕ) (r : ℤ) (hr : ((w+1:ℕ):ℤ)+r=q) :
    (weightConnection p U h q (w+1)).Horizontal (strataConnection p D hs (w+1) r)
      (gradeMap p U q w≫(residueGroupIso p U D hc w q r hr).hom).hom := by
  intro x
  funext T
  have : Smooth ((stratumIdeal D T.1).subschemeι≫p) := hs T.1
  let e := residueGroupIso p U D hc w q r hr
  change e.hom (gradeMap p U q w ((weightConnection p U h q (w+1)).deriv x)) T =
    (gaussManinConnection ((stratumIdeal D T.1).subschemeι≫p) r).deriv
      (e.hom (gradeMap p U q w x) T)
  unfold e
  rw [residueGroupIso_apply,residueGroupIso_apply]
  exact stratum_deriv p U D hc h (absolute_adapted_cover p U h) w T q r hr x

private theorem transported_residue {A B C : ModuleCat.{0} K}
    (g : A ⟶ B) (e : B ≅ C) (E : Connection K A) (F : Connection K C)
    (hg : E.Horizontal F (g≫e.hom).hom) :
    E.Horizontal (F.transport e.symm.toLinearEquiv) g.hom := by
  intro x
  have he := F.transport_horizontal e.symm.toLinearEquiv (e.hom (g x))
  change e.inv (F.deriv (e.hom (g x))) =
    (F.transport e.symm.toLinearEquiv).deriv (e.inv (e.hom (g x))) at he
  have hid (z : B) : e.inv (e.hom z)=z := ConcreteCategory.congr_hom e.hom_inv_id z
  rw [hid] at he
  exact (hid (g (E.deriv x))).symm.trans
    ((congrArg (fun a => e.inv a) (hg x)).trans he)

include hc

/-- The actual finite weight filtration preserves exact boundary degrees
on a quasi-compact smooth ambient scheme. -/
theorem log_property [CompactSpace X] [Smooth p] (q : ℤ)
    {P : DifferentialProperty.{0,0} K} (hP : SerreClosed P)
    (hbase : P (gaussManinConnection p q))
    (hstrata : ∀ w : ℕ, ∀ T : Labels ι (w+1),
      P (@gaussManinConnection _ ((stratumIdeal D T.1).subschemeι≫p)
        (hs T.1) (q-(w+1:ℕ)))) :
    P (logConnection p U h q) := by
  let e (w : ℕ) := residueGroupIso p U D hc w q (q-(w+1:ℕ)) (by omega)
  let E (w : ℕ) := strataConnection p D hs (w+1) (q-(w+1:ℕ))
  let F (w : ℕ) := (E w).transport (e w).symm.toLinearEquiv
  have he (w : ℕ) : (weightConnection p U h q (w+1)).Horizontal (E w)
      (gradeMap p U q w≫(e w).hom).hom :=
    residue_horizontal p U D hc h hs q w (q-(w+1:ℕ)) (by omega)
  let W := horizontalWeightsOfGrades p U h q F
    (fun w => transported_residue (gradeMap p U q w) (e w) _ _ (he w))
  refine W.log_property h hP (gaussManinConnection p q)
    (regularHyperIso_horizontal p U h q) hbase ?_
  intro w
  apply hP.equiv (E w) (F w) (e w).symm.toLinearEquiv
    ((E w).transport_horizontal _)
  exact hP.family _ (hstrata w)

variable {V : Type} [AddCommGroup V] [Module K V] {G : Connection K V}

/-- A simple constituent comes either from the ambient degree or from
an actual smooth boundary intersection in the exactly shifted degree. -/
theorem simple_constituent [CompactSpace X] [Smooth p] (q : ℤ) (hG : G.Simple)
    (hGlog : G.IsSubquotientOf (logConnection p U h q)) :
    G.IsSubquotientOf (gaussManinConnection p q) ∨
      ∃ (w : ℕ) (T : Labels ι (w+1)),
        G.IsSubquotientOf (@gaussManinConnection _
          ((stratumIdeal D T.1).subschemeι≫p) (hs T.1) (q-(w+1:ℕ))) := by
  by_contra! hn
  exact log_property p U D hc h hs q hG.exclusion_serreClosed hn.1 hn.2 hGlog

end
end BinomialPowerSums.DivisorialLog.SmoothBoundary
