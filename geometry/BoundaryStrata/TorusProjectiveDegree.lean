import BoundaryStrata.ProjectiveCone
import BoundaryStrata.TorusProjectiveModification
import BinomialPowerSums.MiddleConstituentTwo

/-! # Actual projective middle-degree realizations of the torus seeds

The affine-cone construction proves absolute projectivity of the chosen
smooth compactifications and all their closed boundary strata. The final
statements give actual finite projective-space embeddings over `ℚ(z)` and
connect to the existing `ProjectiveDegree` predicate. The fifth-power
realization still has degree in `{1,2,3}`; no lower-degree exclusion beyond
degree zero is asserted here.
-/

namespace BinomialPowerSums.BoundaryResolution.ClosureResolution

open AlgebraicGeometry CategoryTheory DivisorialLog ParameterCotangent
open PeriodSubquotient RelativePeriodAlgebra ProjectiveEmbedding ProjectivePolynomialChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] [CharZero k] {A : Type} [CommRing A] [Algebra k A]
  [IsDomain A] (C : ClosureResolution (k := k) A)

/-- The complete chosen SNC compactification is projective over its
original field. The proof applies the actual affine-cone construction to
the two finite blowup sequences. -/
theorem resolved_projective : IsProjective C.resolved.toBase := by
  have : IsProjective C.closureMap := C.closureMap_projective
  have : IsProjective C.toBase :=
    ProjectiveCone.projective_blowup_sequence k C.closureMap C.sequence
  exact ProjectiveCone.projective_blowup_sequence k C.toBase C.resolved.sequence

/-- The chosen SNC resolution has a single finite projective-space
embedding over the original field, with the actual structural morphism. -/
theorem resolved_projective_embedding :
    ∃ (n : ℕ) (i : C.resolved.sequence.last ⟶ projectiveSpace (Option (Fin n)) k),
      IsClosedImmersion i ∧ i ≫ structureMap (Option (Fin n)) k = C.resolved.toBase := by
  have : IsProjective C.resolved.toBase := C.resolved_projective
  exact projective_affine_embedding C.resolved.toBase

end
end BinomialPowerSums.BoundaryResolution.ClosureResolution

namespace BinomialPowerSums.BoundaryResolution.ClosureResolution

open AlgebraicGeometry CategoryTheory DivisorialLog ParameterCotangent
open PeriodSubquotient RelativePeriodAlgebra ProjectiveEmbedding
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

variable (A : Type) [CommRing A] [Algebra K A] [Algebra.Smooth K A] [IsDomain A]
  (C : ClosureResolution (k := K) A)
  {M : Type} [AddCommGroup M] [Module K M] {G : Connection K M}

include C in
/-- A simple constituent of middle affine cohomology has a genuinely
projective realization in a degree equal to the realizing scheme's
relative dimension, bounded by the original middle degree. -/
theorem simple_affine_middle_projective_degree_le (q : ℕ)
    [SmoothOfRelativeDimension q (Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    (hG : G.Simple) (hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K A))))
    (hf : G.IsSubquotientOf (@gaussManinConnection _
      (Spec.map (CommRingCat.ofHom (algebraMap K A))) hs (q : ℤ))) :
    ∃ m : ℕ, m ≤ q ∧ ∃ (Y : Scheme) (p : Y ⟶ Spec (.of K)) (hp : Smooth p),
      IsProjective p ∧ SmoothOfRelativeDimension m p ∧
        G.IsSubquotientOf (@gaussManinConnection Y p hp (m : ℤ)) := by
  have : IsProjective C.resolved.toBase := C.resolved_projective
  have : SmoothOfRelativeDimension q C.resolved.toBase := C.resolved_dimension q
  rcases C.resolved.simple_affine_constituent A C.over_base q hG hf with
    ha | ⟨w,hw,T,hT⟩
  · exact ⟨q,le_rfl,C.resolved.sequence.last,C.resolved.toBase,C.resolved.smooth,
      inferInstance,inferInstance,ha⟩
  · let i := (stratumIdeal C.resolved.components T.1).subschemeι
    have : IsClosedImmersion i := inferInstance
    have hproj : IsProjective (i ≫ C.resolved.toBase) :=
      projective_closed_comp i C.resolved.toBase
    refine ⟨q-(w+1),by omega,(stratumIdeal C.resolved.components T.1).subscheme,
      i ≫ C.resolved.toBase,(C.resolved.smooth_proper_stratum T.1).1,hproj,?_,?_⟩
    · simpa only [T.2] using C.resolved.stratum_relative_dimension q T.1
    · have hd : ((q-(w+1) : ℕ) : ℤ) = (q : ℤ)-(w+1:ℕ) := by omega
      rw [hd]
      exact hT

end
end BinomialPowerSums.BoundaryResolution.ClosureResolution

namespace BinomialPowerSums.TorusProjectiveDegree

open AlgebraicGeometry CategoryTheory BoundaryResolution TorusHypersurface TorusProperDegree
open ParameterCotangent RelativePeriodAlgebra PeriodSubquotient HarmonicPeriods
open ProjectivePolynomialChart ProjectiveEmbedding
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance] HasDerivedCategory.standard rationalParameter ordinary_smooth alternating_smooth
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

variable {M : Type} [AddCommGroup M] [Module K M]
  (G : Connection K M) (hG : G.Simple)
  (hscalar : ¬ G.IsSubquotientOf (TorusResidue.scalarConnection («K» := K)))

/-- The projective-bundle property gives exactly the actual finite
embedding required by the repository's `ProjectiveDegree` predicate. -/
theorem projectiveDegree_of_realization (m : ℕ) {Y : Scheme}
    (p : Y ⟶ Spec (.of K)) (hs : Smooth p) [IsProjective p]
    (hf : G.IsSubquotientOf (@gaussManinConnection Y p hs (m : ℤ))) :
    ProjectiveDegree m G := by
  obtain ⟨n,i,hi,hover⟩ := projective_affine_embedding p
  exact ⟨Y,p,hs,n,i,hi,hover,hf⟩

include hG hscalar in
/-- A nonscalar simple ordinary seed constituent has an actual
projective middle-degree realization over its original parameter field. -/
theorem ordinary_middle_projective_degree_le (n : ℕ)
    (hseed : G.IsSubquotientOf
      (formalDerivativeConnection (PowerSeries.mk (fun k => (ordinary (n+2) k : ℚ))))) :
    ∃ m : ℕ, m ≤ n ∧ ∃ (Y : Scheme) (p : Y ⟶ Spec (.of K)) (hs : Smooth p),
      IsProjective p ∧ SmoothOfRelativeDimension m p ∧
        G.IsSubquotientOf (@gaussManinConnection Y p hs (m : ℤ)) := by
  have hf := TorusAmbientCohomology.ordinary_seed_hypersurface G hG hscalar n hseed
  have hc := polar_to_coordinates (n+1) (ordinarySymbol (n+1)) (n : ℤ) hG hf
  have : SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap K (OrdinaryRing (n+1))))) :=
    ordinary_relative_dimension n
  exact (ordinaryClosureResolution n).simple_affine_middle_projective_degree_le
    (OrdinaryRing (n+1)) n hG (ordinary_scheme_smooth (n+1)) hc

include hG hscalar in
/-- The signed seed construction gives the same actual projective
realization, without extending the parameter field. -/
theorem alternating_middle_projective_degree_le (n : ℕ)
    (hseed : G.IsSubquotientOf
      (formalDerivativeConnection (PowerSeries.mk (fun k => (alternating (n+2) k : ℚ))))) :
    ∃ m : ℕ, m ≤ n ∧ ∃ (Y : Scheme) (p : Y ⟶ Spec (.of K)) (hs : Smooth p),
      IsProjective p ∧ SmoothOfRelativeDimension m p ∧
        G.IsSubquotientOf (@gaussManinConnection Y p hs (m : ℤ)) := by
  have hf := TorusAmbientCohomology.alternating_seed_hypersurface G hG hscalar n hseed
  have hc := polar_to_coordinates (n+1) (alternatingSymbol (n+1)) (n : ℤ) hG hf
  have : SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlternatingRing (n+1))))) :=
    alternating_relative_dimension n
  exact (alternatingClosureResolution n).simple_affine_middle_projective_degree_le
    (AlternatingRing (n+1)) n hG (alternating_scheme_smooth (n+1)) hc

/-- The scalar coefficient connection already has a projective realization
in degree zero, on the spectrum of the original parameter field. -/
theorem scalar_projective_degree_zero :
    ProjectiveDegree 0 (TorusResidue.scalarConnection («K» := K)) :=
  finite_field_degree K (TorusResidue.scalarConnection («K» := K))
    Differential.deriv (fun _ => rfl)

include hG in
/-- Every simple ordinary seed constituent has projective degree at most
`r-2`; scalar constituents are included by their actual degree-zero model. -/
theorem ordinary_simple_projective_degree_le (n : ℕ)
    (hseed : G.IsSubquotientOf
      (formalDerivativeConnection (PowerSeries.mk (fun k => (ordinary (n+2) k : ℚ))))) :
    ∃ m : ℕ, m ≤ n ∧ ProjectiveDegree m G := by
  by_cases hscalar : G.IsSubquotientOf (TorusResidue.scalarConnection («K» := K))
  · exact ⟨0,Nat.zero_le _,scalar_projective_degree_zero.subquotient hscalar⟩
  · obtain ⟨m,hm,Y,p,hs,hp,_,hf⟩ :=
      ordinary_middle_projective_degree_le G hG hscalar n hseed
    have : IsProjective p := hp
    exact ⟨m,hm,projectiveDegree_of_realization G m p hs hf⟩

include hG in
/-- Every simple signed seed constituent has projective degree at most
`r-2` over the original parameter field, including scalar constituents. -/
theorem alternating_simple_projective_degree_le (n : ℕ)
    (hseed : G.IsSubquotientOf
      (formalDerivativeConnection (PowerSeries.mk (fun k => (alternating (n+2) k : ℚ))))) :
    ∃ m : ℕ, m ≤ n ∧ ProjectiveDegree m G := by
  by_cases hscalar : G.IsSubquotientOf (TorusResidue.scalarConnection («K» := K))
  · exact ⟨0,Nat.zero_le _,scalar_projective_degree_zero.subquotient hscalar⟩
  · obtain ⟨m,hm,Y,p,hs,hp,_,hf⟩ :=
      alternating_middle_projective_degree_le G hG hscalar n hseed
    have : IsProjective p := hp
    exact ⟨m,hm,projectiveDegree_of_realization G m p hs hf⟩

/-- The actual fifth-power minimal connection has a smooth projective
middle-degree realization, with an explicit finite projective-space
embedding, in a degree between one and three. -/
theorem fifth_middle_projective_degree_one_to_three :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 3 ∧
      ∃ (Y : Scheme) (p : Y ⟶ Spec (.of K)) (hs : Smooth p)
        (n : ℕ) (i : Y ⟶ projectiveSpace (Option (Fin n)) K),
        IsClosedImmersion i ∧ i ≫ structureMap (Option (Fin n)) K = p ∧
          SmoothOfRelativeDimension m p ∧
            FifthFrobenius.Full.connection.IsSubquotientOf
              (@gaussManinConnection Y p hs (m : ℤ)) := by
  have hc := polar_to_coordinates 4 (ordinarySymbol 4) 3
    FifthFrobenius.fifth_simple FifthTorusMiddle.fifth_seed_hypersurface
  have : SmoothOfRelativeDimension 3
      (Spec.map (CommRingCat.ofHom (algebraMap K (OrdinaryRing 4)))) :=
    ordinary_relative_dimension 3
  obtain ⟨m,hm,Y,p,hs,hp,hdim,hf⟩ :=
    (ordinaryClosureResolution 3).simple_affine_middle_projective_degree_le
      (OrdinaryRing 4) 3 FifthFrobenius.fifth_simple (ordinary_scheme_smooth 4) hc
  have : IsProjective p := hp
  have hd : SmoothDegree m FifthFrobenius.Full.connection :=
    ⟨Y,p,hs,inferInstance,inferInstance,hf⟩
  have hpos := MiddleDescent.positive_degree (r := 5) (by decide)
    (u := fun n => (ordinary 5 n : ℚ)) (by simp)
    FifthFrobenius.fifth_minimal_with_long_block.1
    FifthFrobenius.rationalOperator_annihilates FifthFrobenius.rationalOperator_leading_ne_zero hd
  obtain ⟨n,i,hi,hover⟩ := projective_affine_embedding p
  exact ⟨m,hpos,hm,Y,p,hs,n,i,hi,hover,hdim,hf⟩

/-- The unconditional fifth-power result in the main geometric-degree
interface, now using an actual projective-space embedding. -/
theorem fifth_projective_degree_one_to_three :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 3 ∧ ProjectiveDegree m FifthFrobenius.Full.connection := by
  obtain ⟨m,hm,hm3,Y,p,hs,n,i,hi,hover,_,hf⟩ := fifth_middle_projective_degree_one_to_three
  exact ⟨m,hm,hm3,Y,p,hs,n,i,hi,hover,hf⟩

end
end BinomialPowerSums.TorusProjectiveDegree
