import BoundaryStrata.TorusPolarDivisor
import BinomialPowerSums.DivisorialSmoothResidue
import Hironaka.Scheme.BlowUpSequence.StrictTransformIntegral

/-! # The first residue on the original torus hypersurface

The actual polar divisor is integral over `ℚ(z)`, hence has exactly one
component.  Its first residue is horizontal and lowers cohomological
degree by one.  In particular degree `r-1` goes to degree `r-2` on the
literal hypersurface.  The constituent statement records the possible
ambient torus contribution; excluding that contribution and identifying
the seed period are separate steps.
-/

namespace BinomialPowerSums.TorusHypersurface
open AlgebraicGeometry CategoryTheory Scheme Scheme.IdealSheafData TopologicalSpace
  BoundaryResolution DivisorialLog ParameterCotangent UniversalExterior
  RelativePeriodAlgebra PeriodSubquotient
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000

variable (d : ℕ) (s : Torus d)
  [IsDomain (GenericHypersurface.CoordinateRing (Torus d) s)]

omit [IsDomain (GenericHypersurface.CoordinateRing (Torus d) s)] in
private theorem generic_label_eq (η : Spec (.of (Ambient d)))
    (hη : IsGenericPoint η ((polarDivisor d s).support : Set (Spec (.of (Ambient d)))))
    (i : (polarDivisor d s).support.genericPoints) : η=(i : Spec (.of (Ambient d))) :=
  i.property.2 hη.mem (hη.specializes i.property.1)

instance polar_labels_subsingleton : Subsingleton (polarDivisor d s).support.genericPoints := by
  obtain ⟨η,hη⟩ := exists_isGenericPoint_support (polarDivisor d s)
  exact ⟨fun i j => Subtype.ext ((generic_label_eq d s η hη i).symm.trans
    (generic_label_eq d s η hη j))⟩

/-- Every reduced component label denotes the entire original divisor. -/
theorem polar_component_eq (i : (polarDivisor d s).support.genericPoints) :
    polarComponents d s i=polarDivisor d s := by
  obtain ⟨η,hη⟩ := exists_isGenericPoint_support (polarDivisor d s)
  have hi := generic_label_eq d s η hη i
  have he : Closeds.closure {η}=(polarDivisor d s).support :=
    SetLike.coe_injective hη.def
  change vanishingIdeal (Closeds.closure {(i : Spec (.of (Ambient d)))})=polarDivisor d s
  rw [← hi,he,vanishingIdeal_support,radical_eq_self_of_isReduced_subscheme]

/-- A nonempty intersection of polar labels is scheme-theoretically the
same original hypersurface. -/
theorem polar_stratum_eq (T : Finset (polarDivisor d s).support.genericPoints)
    (hT : T.Nonempty) : stratumIdeal (polarComponents d s) T=polarDivisor d s := by
  apply le_antisymm
  · exact iSup_le fun i => (polar_component_eq d s i.1).le
  · obtain ⟨i,hi⟩ := hT
    exact le_iSup_of_le ⟨i,hi⟩ (polar_component_eq d s i).ge

theorem polar_stratum_smooth (T : Finset (polarDivisor d s).support.genericPoints) :
    Smooth ((stratumIdeal (polarComponents d s) T).subschemeι≫ambientMap d) := by
  by_cases hT : T.Nonempty
  · rw [polar_stratum_eq d s T hT]
    infer_instance
  · have he : stratumIdeal (polarComponents d s) T=⊥ :=
      bot_unique (iSup_le fun i => (hT ⟨i.1,i.2⟩).elim)
    rw [he]
    infer_instance

/-- There are no residue strata involving two or more distinct components. -/
theorem polar_only_first_weight {w : ℕ}
    (T : Labels (polarDivisor d s).support.genericPoints (w+1)) : w=0 := by
  have hc : T.1.card≤1 := Finset.card_le_one.mpr fun _ _ _ _ => Subsingleton.elim _ _
  rw [T.2] at hc
  omega

@[instance_reducible] def polarComponentOrder :
    LinearOrder (polarDivisor d s).support.genericPoints := LinearOrder.ofSubsingleton

/-- The first graded de Rham group is identified with degree one lower
on the actual polar divisor, retaining its original parameter field. -/
def firstResidueIso (q : ℤ) :
    hypercohomology (gradedSheafComplex (ambientMap d) (polarComplement d s) 0) q ≅
      strataGroups (ambientMap d) (polarComponents d s) 1 (q-1) := by
  letI := polarComponentOrder d s
  exact residueGroupIso _ _ _ (polar_component_cover d s) 0 q (q-1) (by omega)

/-- The actual horizontal first residue from the first logarithmic weight. -/
def firstResidue (q : ℤ) :
    hypercohomology (weightComplex (ambientMap d) (polarComplement d s) 1) q →ₗ[K]
      strataGroups (ambientMap d) (polarComponents d s) 1 (q-1) :=
  (gradeMap (ambientMap d) (polarComplement d s) q 0≫(firstResidueIso d s q).hom).hom

/-- The residue intertwines the actual Katz–Oda connections, with the
cohomological shift `q → q-1`. -/
theorem firstResidue_horizontal (q : ℤ) :
    (weightConnection (ambientMap d) (polarComplement d s)
      (polar_adapted_cover d s) q 1).Horizontal
      (SmoothBoundary.strataConnection (ambientMap d) (polarComponents d s)
        (polar_stratum_smooth d s) 1 (q-1)) (firstResidue d s q) := by
  let _ := polarComponentOrder d s
  exact SmoothBoundary.residue_horizontal _ _ _ (polar_component_cover d s)
    (polar_adapted_cover d s) (polar_stratum_smooth d s) q 0 (q-1) (by omega)

/-- A simple logarithmic constituent lies either in the same degree on
the torus or in degree one lower on the actual hypersurface. -/
theorem polar_simple_constituent {V : Type} [AddCommGroup V] [Module K V]
    {G : Connection K V} (q : ℤ) (hG : G.Simple)
    (hlog : G.IsSubquotientOf (logConnection (ambientMap d) (polarComplement d s)
      (polar_adapted_cover d s) q)) :
    G.IsSubquotientOf (gaussManinConnection (ambientMap d) q) ∨
      G.IsSubquotientOf (gaussManinConnection ((polarDivisor d s).subschemeι≫ambientMap d)
        (q-1)) := by
  let _ := polarComponentOrder d s
  rcases SmoothBoundary.simple_constituent (ambientMap d) (polarComplement d s)
    (polarComponents d s) (polar_component_cover d s) (polar_adapted_cover d s)
    (polar_stratum_smooth d s) q hG hlog with hb | ⟨w,T,hT⟩
  · exact Or.inl hb
  · right
    have hw : w=0 := polar_only_first_weight d s T
    subst w
    have hn : T.1.Nonempty := Finset.card_pos.mp (by rw [T.2]; decide)
    have transfer (I : (Spec (.of (Ambient d))).IdealSheafData)
        (hI : I=polarDivisor d s) (hS : Smooth (I.subschemeι≫ambientMap d)) :
        G.IsSubquotientOf (@gaussManinConnection _ (I.subschemeι≫ambientMap d) hS (q-1)) →
          G.IsSubquotientOf (gaussManinConnection
            ((polarDivisor d s).subschemeι≫ambientMap d) (q-1)) := by
      subst I
      exact id
    exact transfer _ (polar_stratum_eq d s T.1 hn) _ hT

end
end BinomialPowerSums.TorusHypersurface
