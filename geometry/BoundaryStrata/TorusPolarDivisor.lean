import BoundaryStrata.SmoothCartier
import BoundaryStrata.TorusHypersurfaceSmooth
import BoundaryStrata.ChartBasis
import BinomialPowerSums.TorusAmbient
import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Membership
import Hironaka.Resolution.Algebraic.Snc.DictionaryComponents

/-! # The actual polar divisors in the parameterized split torus

The ideal is the kernel of the literal closed immersion `1-z S=0`.
It is an effective Cartier divisor, is smooth over `ℚ(z)`, and has genuine
normal crossings charts.  For both binomial families its irreducible
component charts therefore give an adapted affine cover of the original
polar complement.  No compactness or properness is required here.
-/

namespace BinomialPowerSums.TorusHypersurface
open AlgebraicGeometry CategoryTheory Scheme Scheme.IdealSheafData TopologicalSpace
  BoundaryResolution DivisorialLog
noncomputable section
local notation "K" => RatFunc ℚ
set_option backward.isDefEq.respectTransparency false

def ambientMap (d : ℕ) : Spec (.of (Ambient d)) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (Ambient d)))

instance ambientMap_smooth (d : ℕ) : Smooth (ambientMap d) := by
  have : Algebra.Smooth ℚ (Torus d) := GenericFiber.smooth_of_regular
  have : Algebra.Smooth K (Ambient d) := inferInstance
  rw [ambientMap, HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr inferInstance

instance ambient_noetherian (d : ℕ) : IsNoetherian (Spec (.of (Ambient d))) :=
  (ambientMap d).isNoetherian_of_field

/-- The actual ideal sheaf of the affine equation, without reduction. -/
def polarDivisor (d : ℕ) (s : Torus d) : (Spec (.of (Ambient d))).IdealSheafData :=
  (GenericHypersurface.inclusion (Torus d) s).ker

theorem polarDivisor_equation (d : ℕ) (s : Torus d) :
    polarDivisor d s = ofIdealTop (Ideal.span
      {(Scheme.ΓSpecIso (.of (Ambient d))).inv
        (GenericHypersurface.equationPolynomial (Torus d) s)}) := by
  rw [polarDivisor, GenericHypersurface.inclusion,
    ker_Spec_map_mk (R := .of (Ambient d)),
    GenericHypersurface.equationIdeal, Ideal.map_span, Set.image_singleton]

/-- The original equation generates an invertible ideal sheaf. -/
theorem polarDivisor_invertible (d : ℕ) (s : Torus d) : (polarDivisor d s).IsInvertible := by
  rw [polarDivisor_equation]
  apply isInvertible_ofIdealTop_span_singleton
  let e := (Scheme.ΓSpecIso (.of (Ambient d))).commRingCatIsoToRingEquiv
  have : IsDomain Γ(Spec (.of (Ambient d)), ⊤) := e.injective.isDomain e.toRingHom
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro hz
  apply equation_ne_zero d s
  apply injective_ΓSpecIso_inv (S := .of (Ambient d))
  simpa only [map_zero] using hz

instance polar_image_iso (d : ℕ) (s : Torus d) :
    IsIso (GenericHypersurface.inclusion (Torus d) s).toImage := by
  let j := GenericHypersurface.inclusion (Torus d) s
  exact IsClosedImmersion.isIso_of_ker_eq j j.imageι j.toImage j.toImage_imageι
    (Scheme.IdealSheafData.ker_subschemeι _).symm

/-- The divisor subscheme is the same smooth affine hypersurface. -/
instance polarDivisor_smooth (d : ℕ) (s : Torus d) :
    Smooth ((polarDivisor d s).subschemeι≫ambientMap d) := by
  let j := GenericHypersurface.inclusion (Torus d) s
  have : IsIso j.toImage := polar_image_iso d s
  have hi : inv j.toImage≫j=j.imageι := (IsIso.inv_comp_eq _).mpr j.toImage_imageι.symm
  have he : (polarDivisor d s).subschemeι≫ambientMap d = inv j.toImage≫
      Spec.map (CommRingCat.ofHom
        (algebraMap K (GenericHypersurface.CoordinateRing (Torus d) s))) := by
    rw [← GenericHypersurface.inclusion_over, ← Category.assoc]
    change j.imageι≫ambientMap d = (inv j.toImage≫j)≫ambientMap d
    rw [hi]
  rw [he]
  have : Smooth (Spec.map (CommRingCat.ofHom
      (algebraMap K (GenericHypersurface.CoordinateRing (Torus d) s)))) :=
    GenericHypersurface.coordinateScheme_smooth (Torus d) s
  infer_instance

instance polarDivisor_integral (d : ℕ) (s : Torus d)
    [IsDomain (GenericHypersurface.CoordinateRing (Torus d) s)] :
    IsIntegral (polarDivisor d s).subscheme := by
  have : IsIso (GenericHypersurface.inclusion (Torus d) s).toImage := polar_image_iso d s
  exact IsIntegral.of_isIso (GenericHypersurface.inclusion (Torus d) s).toImage

theorem polarDivisor_smooth_divisor (d : ℕ) (s : Torus d) :
    IsSmoothDivisor (polarDivisor d s) :=
  smooth_divisor_of_invertible (ambientMap d) _ (polarDivisor_invertible d s)

/-- The literal polar divisor is already an SNC family in the torus. -/
theorem polarDivisor_snc (d : ℕ) (s : Torus d) :
    ((DivisorFamily.empty (Spec (.of (Ambient d)))).append (polarDivisor d s)).IsSnc :=
  snc_of_smooth_invertible (ambientMap d) _ (polarDivisor_invertible d s)

/-- The original polar complement. -/
abbrev polarComplement (d : ℕ) (s : Torus d) := (polarDivisor d s).support.compl

private theorem polar_union (d : ℕ) (s : Torus d)
    [IsDomain (GenericHypersurface.CoordinateRing (Torus d) s)] :
    ((DivisorFamily.empty (Spec (.of (Ambient d)))).append (polarDivisor d s)).unionIdeal =
      polarDivisor d s := by
  let E := (DivisorFamily.empty (Spec (.of (Ambient d)))).append (polarDivisor d s)
  have hs : E.support=(polarDivisor d s).support := by
    apply le_antisymm
    · apply iSup_le
      intro i
      rcases i with a | u
      · exact a.elim
      · exact le_rfl
    · exact le_iSup_of_le (toLex (Sum.inr PUnit.unit)) le_rfl
  change vanishingIdeal E.support=polarDivisor d s
  rw [hs, vanishingIdeal_support, radical_eq_self_of_isReduced_subscheme]

theorem polar_components_snc (d : ℕ) (s : Torus d)
    [IsDomain (GenericHypersurface.CoordinateRing (Torus d) s)] :
    (polarDivisor d s).componentFamily.IsSnc := by
  apply (Hironaka.Sequence.isSncBoundary_iff_isSnc_componentFamily
    (ambientMap d) (polarDivisor d s)).mp
  have h := Hironaka.Sequence.IsSnc.isSncBoundary_unionIdeal
    (ambientMap d) (polarDivisor_snc d s)
  rwa [polar_union d s] at h

/-- Global labels retain the actual reduced polar components. -/
abbrev polarComponents (d : ℕ) (s : Torus d) :=
  reducedComponent (fun i : (polarDivisor d s).support.genericPoints =>
    (i : Spec (.of (Ambient d))))

/-- The geometric hypotheses of the logarithmic residue comparison hold
on the original affine torus and its actual polar complement. -/
theorem polar_component_cover (d : ℕ) (s : Torus d)
    [IsDomain (GenericHypersurface.CoordinateRing (Torus d) s)]
    (x : Spec (.of (Ambient d))) :
    ∃ V, x∈V ∧ Nonempty (ComponentChart (ambientMap d) (polarComplement d s) V
      (polarComponents d s)) := by
  obtain ⟨C⟩ := exists_sncChartAt (ambientMap d) (polarDivisor d s).componentFamily
    (polar_components_snc d s) x
  exact ⟨C.ambient.1.ι ''ᵁ C.U.1, ⟨⟨x,C.mem_ambient⟩,C.mem,rfl⟩,
    ⟨SncChartAt.labeled C _ (mem_boundary_compl_iff (polarDivisor d s))⟩⟩

theorem polar_adapted_cover (d : ℕ) (s : Torus d)
    [IsDomain (GenericHypersurface.CoordinateRing (Torus d) s)]
    (x : Spec (.of (Ambient d))) :
    ∃ V, x∈V ∧ Nonempty (Adapted (ambientMap d) (polarComplement d s) V) := by
  obtain ⟨V,hx,⟨C⟩⟩ := polar_component_cover d s x
  exact ⟨V,hx,⟨C.toAdapted⟩⟩

/-- Both original binomial polar complements admit the actual adapted cover,
uniformly for `r=n+2`. -/
theorem both_polar_adapted (n : ℕ) :
    (∀ x : Spec (.of (Ambient (n+1))), ∃ V, x∈V ∧ Nonempty
      (Adapted (ambientMap (n+1)) (polarComplement (n+1) (ordinarySymbol (n+1))) V)) ∧
    (∀ x : Spec (.of (Ambient (n+1))), ∃ V, x∈V ∧ Nonempty
      (Adapted (ambientMap (n+1)) (polarComplement (n+1) (alternatingSymbol (n+1))) V)) :=
  ⟨polar_adapted_cover _ _,polar_adapted_cover _ _⟩

end
end BinomialPowerSums.TorusHypersurface
