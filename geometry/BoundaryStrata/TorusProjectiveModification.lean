import BoundaryStrata.ProjectiveModification
import BoundaryStrata.TorusProperDegree
import BoundaryStrata.StratumRelativeDimension

/-! # Middle-degree seed realizations over actual projective closures

The original affine hypersurface, its actual projective closure, and the
projective morphism from the smooth proper realization to that closure are
retained together. The cohomological degree equals the relative dimension
of the realizing scheme. The field remains `ℚ(z)` throughout.

The realizing scheme can be a boundary stratum of the ambient modification;
its projective map to the closure need not be birational. The structural
map of the smooth proper scheme is not asserted to be projective: that
further conclusion requires the global composition bridge.
-/

namespace BinomialPowerSums.BoundaryResolution.ClosureResolution

open AlgebraicGeometry CategoryTheory DivisorialLog ParameterCotangent
open PeriodSubquotient RelativePeriodAlgebra
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

variable (A : Type) [CommRing A] [Algebra K A] [Algebra.Smooth K A] [IsDomain A]
  (C : ClosureResolution (k := K) A)
  {M : Type} [AddCommGroup M] [Module K M] {G : Connection K M}

/-- A simple affine constituent has a smooth proper realization in a
bounded degree, together with a projective morphism to the same actual
projective closure from which the SNC model was constructed. -/
theorem simple_affine_projective_modification_degree_le (q : ℕ) (hG : G.Simple)
    (hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K A))))
    (hf : G.IsSubquotientOf (@gaussManinConnection _
      (Spec.map (CommRingCat.ofHom (algebraMap K A))) hs (q : ℤ))) :
    ∃ m : ℕ, m ≤ q ∧ ∃ (Y : Scheme) (p : Y ⟶ Spec (.of K)) (hp : Smooth p)
      (π : Y ⟶ C.closure), IsProjective π ∧ π ≫ C.closureMap = p ∧ IsProper p ∧
      G.IsSubquotientOf (@gaussManinConnection Y p hp (m : ℤ)) := by
  have : IsProjective C.modification := C.modification_projective
  rcases C.resolved.simple_affine_constituent A C.over_base q hG hf with
    ha | ⟨w,hw,T,hT⟩
  · exact ⟨q,le_rfl,C.resolved.sequence.last,C.resolved.toBase,C.resolved.smooth,
      C.modification,inferInstance,C.modification_over,C.resolved.proper,ha⟩
  · let i := (stratumIdeal C.resolved.components T.1).subschemeι
    have : IsClosedImmersion i := inferInstance
    have hπ : IsProjective (i ≫ C.modification) :=
      ProjectiveEmbedding.projective_closed_comp i C.modification
    refine ⟨q-(w+1),by omega,(stratumIdeal C.resolved.components T.1).subscheme,
      i ≫ C.resolved.toBase,(C.resolved.smooth_proper_stratum T.1).1,
      i ≫ C.modification,hπ,?_,(C.resolved.smooth_proper_stratum T.1).2,?_⟩
    · rw [Category.assoc,C.modification_over]
    · have hd : ((q-(w+1) : ℕ) : ℤ) = (q : ℤ)-(w+1:ℕ) := by omega
      rw [hd]
      exact hT

/-- If the affine class is in its middle degree, residue extraction
preserves that equality: the resulting smooth proper scheme has dimension
equal to its cohomological degree. -/
theorem simple_affine_middle_projective_modification_degree_le (q : ℕ)
    [SmoothOfRelativeDimension q (Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    (hG : G.Simple) (hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K A))))
    (hf : G.IsSubquotientOf (@gaussManinConnection _
      (Spec.map (CommRingCat.ofHom (algebraMap K A))) hs (q : ℤ))) :
    ∃ m : ℕ, m ≤ q ∧ ∃ (Y : Scheme) (p : Y ⟶ Spec (.of K)) (hp : Smooth p)
      (π : Y ⟶ C.closure), IsProjective π ∧ π ≫ C.closureMap = p ∧ IsProper p ∧
      SmoothOfRelativeDimension m p ∧
      G.IsSubquotientOf (@gaussManinConnection Y p hp (m : ℤ)) := by
  have : IsProjective C.modification := C.modification_projective
  have : SmoothOfRelativeDimension q C.resolved.toBase := C.resolved_dimension q
  rcases C.resolved.simple_affine_constituent A C.over_base q hG hf with
    ha | ⟨w,hw,T,hT⟩
  · exact ⟨q,le_rfl,C.resolved.sequence.last,C.resolved.toBase,C.resolved.smooth,
      C.modification,inferInstance,C.modification_over,C.resolved.proper,inferInstance,ha⟩
  · let i := (stratumIdeal C.resolved.components T.1).subschemeι
    have : IsClosedImmersion i := inferInstance
    have hπ : IsProjective (i ≫ C.modification) :=
      ProjectiveEmbedding.projective_closed_comp i C.modification
    refine ⟨q-(w+1),by omega,(stratumIdeal C.resolved.components T.1).subscheme,
      i ≫ C.resolved.toBase,(C.resolved.smooth_proper_stratum T.1).1,
      i ≫ C.modification,hπ,?_,(C.resolved.smooth_proper_stratum T.1).2,?_,?_⟩
    · rw [Category.assoc,C.modification_over]
    · simpa only [T.2] using C.resolved.stratum_relative_dimension q T.1
    · have hd : ((q-(w+1) : ℕ) : ℤ) = (q : ℤ)-(w+1:ℕ) := by omega
      rw [hd]
      exact hT

end
end BinomialPowerSums.BoundaryResolution.ClosureResolution

namespace BinomialPowerSums.TorusHypersurface

open AlgebraicGeometry CategoryTheory BoundaryResolution
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] ordinary_smooth alternating_smooth
set_option backward.isDefEq.respectTransparency false

/-- The actual projective closure and strong resolution of the ordinary
torus hypersurface for exponent `n+2`. -/
def ordinaryClosureResolution (n : ℕ) : ClosureResolution (k := K) (OrdinaryRing (n+1)) :=
  closureResolution (OrdinaryRing (n+1))

/-- The actual projective closure and strong resolution of the signed
torus hypersurface, over its original parameter field. -/
def alternatingClosureResolution (n : ℕ) : ClosureResolution (k := K) (AlternatingRing (n+1)) :=
  closureResolution (AlternatingRing (n+1))

theorem ordinary_modification_projective (n : ℕ) :
    IsProjective (ordinaryClosureResolution n).modification :=
  (ordinaryClosureResolution n).modification_projective

theorem alternating_modification_projective (n : ℕ) :
    IsProjective (alternatingClosureResolution n).modification :=
  (alternatingClosureResolution n).modification_projective

theorem ordinary_modification_dimension (n : ℕ) :
    SmoothOfRelativeDimension n (ordinaryClosureResolution n).resolved.toBase := by
  have : SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap K (OrdinaryRing (n+1))))) := by
    simpa only [ordinaryMap] using ordinary_relative_dimension n
  exact (ordinaryClosureResolution n).resolved_dimension n

theorem alternating_modification_dimension (n : ℕ) :
    SmoothOfRelativeDimension n (alternatingClosureResolution n).resolved.toBase := by
  have : SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlternatingRing (n+1))))) := by
    simpa only [alternatingMap] using alternating_relative_dimension n
  exact (alternatingClosureResolution n).resolved_dimension n

end
end BinomialPowerSums.TorusHypersurface

namespace BinomialPowerSums.TorusProjectiveModification

open AlgebraicGeometry CategoryTheory BoundaryResolution TorusHypersurface TorusProperDegree
open ParameterCotangent RelativePeriodAlgebra PeriodSubquotient HarmonicPeriods
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] rationalParameter ordinary_smooth alternating_smooth
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {M : Type} [AddCommGroup M] [Module K M]
  (G : Connection K M) (hG : G.Simple)
  (hscalar : ¬ G.IsSubquotientOf (TorusResidue.scalarConnection («K» := K)))

include hG hscalar in
/-- The ordinary seed realization retains a projective map to the
actual closure of its literal torus hypersurface. -/
theorem ordinary_seed_projective_modification_degree_le (n : ℕ)
    (hseed : G.IsSubquotientOf
      (formalDerivativeConnection (PowerSeries.mk (fun k => (ordinary (n+2) k : ℚ))))) :
    ∃ m : ℕ, m ≤ n ∧ ∃ (Y : Scheme) (p : Y ⟶ Spec (.of K)) (hs : Smooth p)
      (π : Y ⟶ (ordinaryClosureResolution n).closure), IsProjective π ∧
      π ≫ (ordinaryClosureResolution n).closureMap = p ∧ IsProper p ∧
      SmoothOfRelativeDimension m p ∧
      G.IsSubquotientOf (@gaussManinConnection Y p hs (m : ℤ)) := by
  have hf := TorusAmbientCohomology.ordinary_seed_hypersurface G hG hscalar n hseed
  have hc := polar_to_coordinates (n+1) (ordinarySymbol (n+1)) (n : ℤ) hG hf
  have : SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap K (OrdinaryRing (n+1))))) :=
    ordinary_relative_dimension n
  exact (ordinaryClosureResolution n).simple_affine_middle_projective_modification_degree_le
    (OrdinaryRing (n+1)) n hG (ordinary_scheme_smooth (n+1)) hc

include hG hscalar in
/-- The signed seed realization retains a projective map to its actual
closure, without changing the parameter field. -/
theorem alternating_seed_projective_modification_degree_le (n : ℕ)
    (hseed : G.IsSubquotientOf
      (formalDerivativeConnection (PowerSeries.mk (fun k => (alternating (n+2) k : ℚ))))) :
    ∃ m : ℕ, m ≤ n ∧ ∃ (Y : Scheme) (p : Y ⟶ Spec (.of K)) (hs : Smooth p)
      (π : Y ⟶ (alternatingClosureResolution n).closure), IsProjective π ∧
      π ≫ (alternatingClosureResolution n).closureMap = p ∧ IsProper p ∧
      SmoothOfRelativeDimension m p ∧
      G.IsSubquotientOf (@gaussManinConnection Y p hs (m : ℤ)) := by
  have hf := TorusAmbientCohomology.alternating_seed_hypersurface G hG hscalar n hseed
  have hc := polar_to_coordinates (n+1) (alternatingSymbol (n+1)) (n : ℤ) hG hf
  have : SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlternatingRing (n+1))))) :=
    alternating_relative_dimension n
  exact (alternatingClosureResolution n).simple_affine_middle_projective_modification_degree_le
    (AlternatingRing (n+1)) n hG (alternating_scheme_smooth (n+1)) hc

/-- The actual fifth-power minimal module occurs in middle cohomology
of a smooth proper scheme of dimension between one and three, with a
projective morphism to the constructed projective closure of its actual
affine hypersurface. -/
theorem fifth_seed_projective_modification_degree_one_to_three :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 3 ∧ ∃ (Y : Scheme) (p : Y ⟶ Spec (.of K)) (hs : Smooth p)
      (π : Y ⟶ (ordinaryClosureResolution 3).closure), IsProjective π ∧
      π ≫ (ordinaryClosureResolution 3).closureMap = p ∧ IsProper p ∧
      SmoothOfRelativeDimension m p ∧
      FifthFrobenius.Full.connection.IsSubquotientOf (@gaussManinConnection Y p hs (m : ℤ)) := by
  have hc := polar_to_coordinates 4 (ordinarySymbol 4) 3
    FifthFrobenius.fifth_simple FifthTorusMiddle.fifth_seed_hypersurface
  have : SmoothOfRelativeDimension 3
      (Spec.map (CommRingCat.ofHom (algebraMap K (OrdinaryRing 4)))) :=
    ordinary_relative_dimension 3
  obtain ⟨m,hm,Y,p,hs,π,hπ,hπp,hp,hdim,hf⟩ :=
    (ordinaryClosureResolution 3).simple_affine_middle_projective_modification_degree_le
      (OrdinaryRing 4) 3 FifthFrobenius.fifth_simple (ordinary_scheme_smooth 4) hc
  have : IsProper p := hp
  have hd : SmoothDegree m FifthFrobenius.Full.connection :=
    ⟨Y,p,hs,inferInstance,inferInstance,hf⟩
  have hpos := MiddleDescent.positive_degree (r := 5) (by decide)
    (u := fun n => (ordinary 5 n : ℚ)) (by simp)
    FifthFrobenius.fifth_minimal_with_long_block.1
    FifthFrobenius.rationalOperator_annihilates FifthFrobenius.rationalOperator_leading_ne_zero hd
  exact ⟨m,hpos,hm,Y,p,hs,π,hπ,hπp,hp,hdim,hf⟩

end
end BinomialPowerSums.TorusProjectiveModification
