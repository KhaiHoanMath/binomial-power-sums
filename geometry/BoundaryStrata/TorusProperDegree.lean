import BoundaryStrata.SmoothAffineComparison
import BoundaryStrata.SmoothAffineCompactification
import BoundaryStrata.TorusRelativeDimension
import BoundaryStrata.FifthTorusMiddle
import BinomialPowerSums.MiddleDescentOrder

/-! # Actual torus compactifications and bounded proper realizations

The literal ordinary and normalized signed hypersurfaces over `ℚ(z)` admit
smooth proper integral SNC compactifications of dimension `r-2`. Their nonscalar
simple seed constituents consequently occur in smooth proper cohomology in some
nonnegative degree at most `r-2`. For the actual ordinary fifth-power module,
degree zero is excluded and the resulting degree lies between one and three.

These statements provide proper realizations. They do not assert the separate
formal `IsProjective` structure or exclude degrees one and two for the fifth seed.
-/

/-! ## Actual SNC compactifications of the two torus hypersurface families

The coordinate algebras here are the literal quotients by `1-z S`, over
the original field `ℚ(z)`. Smoothness and integrality give their smooth
proper compactifications. Resolving the boundary preserves the whole
original hypersurface and its exact relative dimension `r-2`.

For the signed family no geometric integrality is asserted. Every scheme,
morphism, and boundary below is constructed over `ℚ(z)` itself.
-/

namespace BinomialPowerSums.TorusHypersurface
open AlgebraicGeometry CategoryTheory BoundaryResolution
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] ordinary_smooth alternating_smooth
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 700000

/-- A smooth proper compactification of the actual ordinary hypersurface
for exponent `r=n+2`. -/
def ordinaryCompactification (n : ℕ) : AffineCompactification (k := K) (OrdinaryRing (n+1)) :=
  affineCompactification (OrdinaryRing (n+1))

/-- A smooth proper compactification of the actual normalized signed
hypersurface over the original parameter field. -/
def alternatingCompactification (n : ℕ) :
    AffineCompactification (k := K) (AlternatingRing (n+1)) :=
  affineCompactification (AlternatingRing (n+1))

/-- The ordinary hypersurface with its entire SNC boundary at infinity. -/
abbrev ordinaryResolved (n : ℕ) := (ordinaryCompactification n).resolution

/-- The normalized signed hypersurface with its entire SNC boundary at infinity. -/
abbrev alternatingResolved (n : ℕ) := (alternatingCompactification n).resolution

theorem ordinary_resolved_over (n : ℕ) :
    (ordinaryResolved n).openMap ≫ (ordinaryResolved n).toBase = ordinaryMap (n+1) :=
  (ordinaryCompactification n).resolution_open_over

theorem alternating_resolved_over (n : ℕ) :
    (alternatingResolved n).openMap ≫ (alternatingResolved n).toBase = alternatingMap (n+1) :=
  (alternatingCompactification n).resolution_open_over

/-- The proper ordinary model has the literal hypersurface dimension. -/
theorem ordinary_resolved_dimension (n : ℕ) :
    SmoothOfRelativeDimension n (ordinaryResolved n).toBase := by
  have : SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap K (OrdinaryRing (n+1))))) := by
    simpa only [ordinaryMap] using ordinary_relative_dimension n
  exact (ordinaryCompactification n).resolution_relative_dimension n

/-- The proper signed model has the literal hypersurface dimension over
`ℚ(z)`, without changing the parameter field. -/
theorem alternating_resolved_dimension (n : ℕ) :
    SmoothOfRelativeDimension n (alternatingResolved n).toBase := by
  have : SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlternatingRing (n+1))))) := by
    simpa only [alternatingMap] using alternating_relative_dimension n
  exact (alternatingCompactification n).resolution_relative_dimension n

/-- Both families now have constructed smooth proper integral SNC models
of the precise middle-degree dimension. -/
theorem both_resolved_properties (n : ℕ) :
    SmoothOfRelativeDimension n (ordinaryResolved n).toBase ∧
    SmoothOfRelativeDimension n (alternatingResolved n).toBase ∧
    IsProper (ordinaryResolved n).toBase ∧ IsProper (alternatingResolved n).toBase ∧
    IsIntegral (ordinaryResolved n).sequence.last ∧
    IsIntegral (alternatingResolved n).sequence.last ∧
    (ordinaryResolved n).boundary.IsInvertible ∧
    (alternatingResolved n).boundary.IsInvertible ∧
    (ordinaryResolved n).boundary.IsSncBoundary ∧
    (alternatingResolved n).boundary.IsSncBoundary :=
  ⟨ordinary_resolved_dimension n,alternating_resolved_dimension n,
    (ordinaryResolved n).proper,(alternatingResolved n).proper,
    inferInstance,inferInstance,(ordinaryResolved n).cartier,(alternatingResolved n).cartier,
    (ordinaryResolved n).snc,(alternatingResolved n).snc⟩

/-- The whole original ordinary hypersurface is the boundary complement. -/
theorem ordinary_resolved_complement (n : ℕ) :
    (ordinaryResolved n).openMap.opensRange = (ordinaryResolved n).boundary.support.compl :=
  (ordinaryResolved n).openMap_range

/-- The whole original signed hypersurface is the boundary complement. -/
theorem alternating_resolved_complement (n : ℕ) :
    (alternatingResolved n).openMap.opensRange = (alternatingResolved n).boundary.support.compl :=
  (alternatingResolved n).openMap_range

end
end BinomialPowerSums.TorusHypersurface

/-! ## Proper realizations in degrees bounded by the torus middle degree

The original quotient rings and the polar-divisor subschemes are identified
horizontally. The actual torus residue constituent can consequently enter
the constructed SNC compactification of the literal hypersurface. The
boundary filtration yields a smooth proper realization in a nonnegative
degree at most `r-2`, uniformly for both families and without an assumed
compactification or residue tower.

For the ordinary fifth-power module this is an unconditional proper
realization in some degree at most three. It does not assert that degrees
one and two are excluded, or that the proper morphism has been supplied
with the separate formal `IsProjective` structure.
-/

namespace BinomialPowerSums.TorusProperDegree
open CategoryTheory AlgebraicGeometry Scheme ParameterCotangent RelativePeriodAlgebra
open PeriodSubquotient TorusHypersurface BoundaryResolution HarmonicPeriods
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter ordinary_smooth alternating_smooth
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

/-- The literal quotient algebra and its polar-divisor image have the
same simple Gauss–Manin constituents in the same cohomological degree. -/
theorem polar_to_coordinates (d : ℕ) (s : Torus d) (q : ℤ)
    {M : Type} [AddCommGroup M] [Module K M] {G : Connection K M}
    (hG : G.Simple)
    (hf : G.IsSubquotientOf (gaussManinConnection
      ((polarDivisor d s).subschemeι ≫ ambientMap d) q)) :
    G.IsSubquotientOf (@gaussManinConnection _
      (Spec.map (CommRingCat.ofHom
        (algebraMap K (GenericHypersurface.CoordinateRing (Torus d) s))))
      (GenericHypersurface.coordinateScheme_smooth (Torus d) s) q) := by
  let a := GenericHypersurface.inclusion (Torus d) s
  let p := (polarDivisor d s).subschemeι ≫ ambientMap d
  have : Algebra.Smooth K (GenericHypersurface.CoordinateRing (Torus d) s) :=
    GenericHypersurface.coordinateRing_smooth (Torus d) s
  have hi : a.toImage ≫ p = Spec.map (CommRingCat.ofHom
      (algebraMap K (GenericHypersurface.CoordinateRing (Torus d) s))) := by
    change a.toImage ≫ a.imageι ≫ ambientMap d = _
    rw [← Category.assoc,Scheme.Hom.toImage_imageι]
    exact GenericHypersurface.inclusion_over (Torus d) s
  have h := SmoothAffineIso.simple_constituent
    (GenericHypersurface.CoordinateRing (Torus d) s) p a.toImage hi q hG hf
  have transfer (g : Spec (.of (GenericHypersurface.CoordinateRing (Torus d) s)) ⟶
      Spec (.of K)) (hg : Smooth g)
      (he : g = Spec.map (CommRingCat.ofHom
        (algebraMap K (GenericHypersurface.CoordinateRing (Torus d) s)))) :
      G.IsSubquotientOf (@gaussManinConnection _ g hg q) →
        G.IsSubquotientOf (@gaussManinConnection _
          (Spec.map (CommRingCat.ofHom
            (algebraMap K (GenericHypersurface.CoordinateRing (Torus d) s))))
          (GenericHypersurface.coordinateScheme_smooth (Torus d) s) q) := by
    subst g
    exact id
  exact transfer (a.toImage ≫ p) inferInstance hi h

variable {M : Type} [AddCommGroup M] [Module K M]
  (G : Connection K M) (hG : G.Simple)
  (hscalar : ¬ G.IsSubquotientOf (TorusResidue.scalarConnection («K» := K)))

include hG hscalar in
/-- Every nonscalar simple constituent of the ordinary seed has a genuine
smooth proper realization in a degree bounded by its middle degree. -/
theorem ordinary_seed_proper_degree_le (n : ℕ)
    (hseed : G.IsSubquotientOf
      (formalDerivativeConnection (PowerSeries.mk (fun k => (ordinary (n+2) k : ℚ))))) :
    ∃ m : ℕ, m ≤ n ∧ ∃ (Y : Scheme) (p : Y ⟶ Spec (.of K)) (hs : Smooth p),
      IsProper p ∧ G.IsSubquotientOf (@gaussManinConnection Y p hs (m : ℤ)) := by
  have hf := TorusAmbientCohomology.ordinary_seed_hypersurface G hG hscalar n hseed
  have hc := polar_to_coordinates (n+1) (ordinarySymbol (n+1)) (n : ℤ) hG hf
  exact smooth_affine_simple_proper_degree_le (OrdinaryRing (n+1)) n hG
    (ordinary_scheme_smooth (n+1)) hc

include hG hscalar in
/-- The same proper bound holds for the normalized signed seed over
its original parameter field. -/
theorem alternating_seed_proper_degree_le (n : ℕ)
    (hseed : G.IsSubquotientOf
      (formalDerivativeConnection (PowerSeries.mk (fun k => (alternating (n+2) k : ℚ))))) :
    ∃ m : ℕ, m ≤ n ∧ ∃ (Y : Scheme) (p : Y ⟶ Spec (.of K)) (hs : Smooth p),
      IsProper p ∧ G.IsSubquotientOf (@gaussManinConnection Y p hs (m : ℤ)) := by
  have hf := TorusAmbientCohomology.alternating_seed_hypersurface G hG hscalar n hseed
  have hc := polar_to_coordinates (n+1) (alternatingSymbol (n+1)) (n : ℤ) hG hf
  exact smooth_affine_simple_proper_degree_le (AlternatingRing (n+1)) n hG
    (alternating_scheme_smooth (n+1)) hc

/-- The actual simple rank-four fifth-power module is a subquotient of a
smooth proper Gauss–Manin group in some nonnegative degree at most three. -/
theorem fifth_seed_proper_degree_le_three :
    ∃ m : ℕ, m ≤ 3 ∧ ∃ (Y : Scheme) (p : Y ⟶ Spec (.of K)) (hs : Smooth p),
      IsProper p ∧ FifthFrobenius.Full.connection.IsSubquotientOf
        (@gaussManinConnection Y p hs (m : ℤ)) := by
  have hc := polar_to_coordinates 4 (ordinarySymbol 4) 3
    FifthFrobenius.fifth_simple FifthTorusMiddle.fifth_seed_hypersurface
  exact smooth_affine_simple_proper_degree_le (OrdinaryRing 4) 3
    FifthFrobenius.fifth_simple (ordinary_scheme_smooth 4) hc

/-- Degree zero is excluded by the established transcendence obstruction.
Thus the constructed proper realization of the fifth-power module occurs
in one of the three degrees `1`, `2`, or `3`. -/
theorem fifth_seed_proper_degree_one_to_three :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 3 ∧ ∃ (Y : Scheme) (p : Y ⟶ Spec (.of K))
      (hs : Smooth p), IsProper p ∧ FifthFrobenius.Full.connection.IsSubquotientOf
        (@gaussManinConnection Y p hs (m : ℤ)) := by
  obtain ⟨m,hm,Y,p,hs,hp,hf⟩ := fifth_seed_proper_degree_le_three
  have : IsProper p := hp
  have hd : SmoothDegree m FifthFrobenius.Full.connection :=
    ⟨Y,p,hs,inferInstance,inferInstance,hf⟩
  have hpos := MiddleDescent.positive_degree (r := 5) (by decide)
    (u := fun n => (ordinary 5 n : ℚ)) (by simp)
    FifthFrobenius.fifth_minimal_with_long_block.1
    FifthFrobenius.rationalOperator_annihilates FifthFrobenius.rationalOperator_leading_ne_zero hd
  exact ⟨m,hpos,hm,Y,p,hs,hp,hf⟩

end
end BinomialPowerSums.TorusProperDegree
