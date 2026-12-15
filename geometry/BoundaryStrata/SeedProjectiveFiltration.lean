import BinomialPowerSums.SeedCentralNonscalar
import BinomialPowerSums.SeedSharpMiddle
import BinomialPowerSums.SeedPropagationSeeds
import BoundaryStrata.TorusProjectiveDegree
import BinomialPowerSums.ProjectiveConnectionFiltration

/-! # Bounded projective filtrations for every actual binomial seed

Every ordinary and alternating seed of exponent `r ≥ 2` has a finite
filtration whose simple constituents are horizontal subquotients of
smooth projective de Rham cohomology over the original parameter field,
in nonnegative degrees at most `r-2`.

The proof uses the actual torus periods and resolved compactifications.
Finite-dimensional induction removes the simplicity hypothesis from the
statement about the entire seed connection. Simplicity then gives one
projective middle-degree realization for each entire seed. Sharpness
requires a lower bound on the degree.
-/

namespace BinomialPowerSums.TorusProjectiveDegree

open PeriodSubquotient DifferentialBound HarmonicPeriods DifferentialEquation
open RelativePeriodAlgebra ParameterCotangent Filter Companions
open AlgebraicGeometry CategoryTheory ProjectiveEmbedding ProjectivePolynomialChart
open scoped LaurentSeries RatFunc HahnSeries PowerSeries
noncomputable section
local notation "K" => RatFunc ℚ
attribute [local instance 2000] Ring.toIntAlgebra
attribute [local instance] rationalParameter HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 700000

/-- The simple ordinary-constituent bound retains equality of the
cohomological degree and the realizing model's relative dimension,
including scalar constituents. -/
theorem ordinary_simple_projective_middle_bound {V : Type}
    [AddCommGroup V] [Module K V] (G : Connection K V) (hG : G.Simple) (n : ℕ)
    (hseed : G.IsSubquotientOf
      (formalDerivativeConnection (PowerSeries.mk (fun k => (ordinary (n+2) k : ℚ))))) :
    ProjectiveDegreeAtMost n G := by
  by_cases hscalar : G.IsSubquotientOf (TorusResidue.scalarConnection («K» := K))
  · exact projectiveDegreeAtMost_subquotientClosed n (scalar_projective_middle_bound n) hscalar
  · obtain ⟨m,hm,Y,p,hs,hp,hd,hf⟩ :=
      ordinary_middle_projective_degree_le G hG hscalar n hseed
    have : IsProjective p := hp
    obtain ⟨k,i,hi,hover⟩ := projective_affine_embedding p
    exact ⟨m,hm,Y,p,hs,k,i,hi,hover,hd,hf⟩

/-- The dimension-sensitive simple-constituent bound for the normalized
alternating seeds, without an extension of the parameter field. -/
theorem alternating_simple_projective_middle_bound {V : Type}
    [AddCommGroup V] [Module K V] (G : Connection K V) (hG : G.Simple) (n : ℕ)
    (hseed : G.IsSubquotientOf
      (formalDerivativeConnection (PowerSeries.mk (fun k => (alternating (n+2) k : ℚ))))) :
    ProjectiveDegreeAtMost n G := by
  by_cases hscalar : G.IsSubquotientOf (TorusResidue.scalarConnection («K» := K))
  · exact projectiveDegreeAtMost_subquotientClosed n (scalar_projective_middle_bound n) hscalar
  · obtain ⟨m,hm,Y,p,hs,hp,hd,hf⟩ :=
      alternating_middle_projective_degree_le G hG hscalar n hseed
    have : IsProjective p := hp
    obtain ⟨k,i,hi,hover⟩ := projective_affine_embedding p
    exact ⟨m,hm,Y,p,hs,k,i,hi,hover,hd,hf⟩

section FiniteSubquotients

variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (G : Connection K V)

/-- Every finite-dimensional horizontal subquotient of an ordinary seed
is a finite extension of actual projective cohomological subquotients in
degrees at most `r-2`. Simplicity of that seed is not assumed. -/
theorem ordinary_finite_subquotient_projective_filtration (n : ℕ)
    (hseed : G.IsSubquotientOf
      (formalDerivativeConnection (PowerSeries.mk (fun k => (ordinary (n+2) k : ℚ))))) :
    BoundedProjectiveConnection n G := by
  apply boundedProjectiveConnection_of_simple_constituents n G
  intro W _ _ E hE hEG
  exact ordinary_simple_projective_middle_bound E hE n (hEG.trans hseed)

/-- The same bounded projective filtration holds for every finite
horizontal subquotient of a normalized alternating seed, over `ℚ(z)`.
The signed constant field is retained. -/
theorem alternating_finite_subquotient_projective_filtration (n : ℕ)
    (hseed : G.IsSubquotientOf
      (formalDerivativeConnection (PowerSeries.mk (fun k => (alternating (n+2) k : ℚ))))) :
    BoundedProjectiveConnection n G := by
  apply boundedProjectiveConnection_of_simple_constituents n G
  intro W _ _ E hE hEG
  exact alternating_simple_projective_middle_bound E hE n (hEG.trans hseed)

end FiniteSubquotients

/-- The entire actual ordinary derivative connection, with no simplicity
hypothesis, has projective geometric pieces in degrees `0,...,r-2`. -/
theorem ordinary_seed_projective_filtration (n : ℕ) :
    BoundedProjectiveConnection n
      (formalDerivativeConnection (PowerSeries.mk (fun k => (ordinary (n+2) k : ℚ)))) := by
  have hdf : DFinite (PowerSeries.mk (fun k => (ordinary (n+2) k : ℚ))) :=
    (ordinary_gFunction (n+2) 0 (by omega) (fun _ => 1) _
      (Eventually.of_forall fun _ => by simp)).1
  obtain ⟨μ,hμ⟩ := least_rational_differential_order hdf
  have : FiniteDimensional K
      (formalJetMap (PowerSeries.mk (fun k => (ordinary (n+2) k : ℚ)))).range :=
    (minimalDerivativeBasis hμ).finiteDimensional_of_finite
  exact ordinary_finite_subquotient_projective_filtration _ n (.refl _)

/-- The entire actual alternating derivative connection has the same
degree bound for every exponent at least two. -/
theorem alternating_seed_projective_filtration (n : ℕ) :
    BoundedProjectiveConnection n
      (formalDerivativeConnection (PowerSeries.mk (fun k => (alternating (n+2) k : ℚ)))) := by
  have hdf : DFinite (PowerSeries.mk (fun k => (alternating (n+2) k : ℚ))) :=
    (alternating_gFunction (n+2) 0 (by omega) (fun _ => 1) _
      (Eventually.of_forall fun _ => by simp)).1
  obtain ⟨μ,hμ⟩ := least_rational_differential_order hdf
  have : FiniteDimensional K
      (formalJetMap (PowerSeries.mk (fun k => (alternating (n+2) k : ℚ)))).range :=
    (minimalDerivativeBasis hμ).finiteDimensional_of_finite
  exact alternating_finite_subquotient_projective_filtration _ n (.refl _)

private theorem scalar_module_subquotient {u : ℕ → ℚ} {μ : ℕ}
    (hμ : IsLeast {j | HasRationalOrderAtMost j (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0) :
    (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (formalDerivativeConnection (PowerSeries.mk u)) := by
  let e := minimalOperatorEquiv hμ hM hl
  apply Connection.IsSubquotientOf.of_factor e.toLinearMap LinearMap.id
    (minimalOperatorEquiv_horizontal hμ hM hl) (fun _ => rfl)
  · rw [LinearMap.ker_eq_bot.mpr e.injective]
    exact bot_le
  · exact Function.surjective_id

/-- The bounded projective filtration is a statement about the actual
least scalar differential module `D / D M`, for either seed. -/
theorem seed_minimal_operator_projective_filtration {r : ℕ} (hr : 2 ≤ r)
    {u : ℕ → ℚ}
    (hu : u ∈ ({fun k => (ordinary r k : ℚ), fun k => (alternating r k : ℚ)} :
      Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {j | HasRationalOrderAtMost j (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0) :
    BoundedProjectiveConnection (r-2)
      (scalarOperatorConnection (differentialCoefficients M)) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, r = n+2 := ⟨r-2, by omega⟩
  have hseed : BoundedProjectiveConnection n
      (formalDerivativeConnection (PowerSeries.mk u)) := by
    rcases Set.mem_insert_iff.mp hu with rfl | h
    · exact ordinary_seed_projective_filtration n
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact alternating_seed_projective_filtration n
  have hsub := scalar_module_subquotient hμ hM hl
  exact IteratedExtension.subquotientClosed
    (projectiveDegreeAtMost_subquotientClosed n) hseed hsub

/-- One smooth projective model for the entire ordinary seed module. -/
theorem ordinary_seed_projective (r : ℕ) (hr : 2 ≤ r) :
    ProjectiveDegreeAtMost (r-2) (formalDerivativeConnection (SeedSharp.primary r)) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, r = n+2 := ⟨r-2,by omega⟩
  exact ordinary_simple_projective_middle_bound _
    (SeedPropagation.ordinary_simple (n+2) hr) n (.refl _)

/-- One smooth projective model for the entire alternating seed module. -/
theorem alternating_seed_projective (r : ℕ) (hr : 2 ≤ r) :
    ProjectiveDegreeAtMost (r-2) (formalDerivativeConnection (SeedSharp.signedPrimary r)) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, r = n+2 := ⟨r-2,by omega⟩
  exact alternating_simple_projective_middle_bound _
    (SeedPropagation.alternating_simple (n+2) hr) n (.refl _)

/-- Every least scalar seed module itself is a subquotient of a single
smooth projective middle cohomology group in degree at most r−2. -/
theorem seed_minimal_operator_projective {r : ℕ} (hr : 2 ≤ r)
    {u : ℕ → ℚ}
    (hu : u ∈ ({fun k => (ordinary r k : ℚ), fun k => (alternating r k : ℚ)} :
      Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {j | HasRationalOrderAtMost j (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0) :
    ProjectiveDegreeAtMost (r-2)
      (scalarOperatorConnection (differentialCoefficients M)) := by
  have hseed : ProjectiveDegreeAtMost (r-2) (formalDerivativeConnection (PowerSeries.mk u)) := by
    rcases Set.mem_insert_iff.mp hu with rfl | h
    · exact ordinary_seed_projective r hr
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact alternating_seed_projective r hr
  exact projectiveDegreeAtMost_subquotientClosed (r-2) hseed (scalar_module_subquotient hμ hM hl)

/-- For r ≥ 3 the realizing cohomology degree is strictly positive. -/
theorem seed_minimal_operator_positive_middle {r : ℕ} (hr : 3 ≤ r)
    {u : ℕ → ℚ}
    (hu : u ∈ ({fun k => (ordinary r k : ℚ), fun k => (alternating r k : ℚ)} :
      Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {j | HasRationalOrderAtMost j (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ r-2 ∧
      ∃ (Y : Scheme) (p : Y ⟶ Spec (.of K)) (hs : Smooth p)
        (n : ℕ) (i : Y ⟶ projectiveSpace (Option (Fin n)) K),
        IsClosedImmersion i ∧ i ≫ structureMap (Option (Fin n)) K = p ∧
          SmoothOfRelativeDimension m p ∧
            (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
              (@gaussManinConnection Y p hs (m : ℤ)) := by
  obtain ⟨m,hm,Y,p,hs,n,i,hi,hover,hd,hf⟩ :=
    seed_minimal_operator_projective (r := r) (by omega) hu hμ hM hl
  have : IsProper p := by rw [← hover]; infer_instance
  have hpos := MiddleDescent.positive_degree hr hu hμ hM hl
    (j := m) ⟨Y,p,hs,inferInstance,inferInstance,hf⟩
  exact ⟨m,hpos,hm,Y,p,hs,n,i,hi,hover,hd,hf⟩

/-- Only the positive-degree residue estimate remains in the general
sharpness argument. The seed and projective inputs are unconditional. -/
theorem seed_sharp_of_residue_bound {r : ℕ} (hr : 2 ≤ r)
    {u : ℕ → ℚ}
    (hu : u ∈ ({fun k => (ordinary r k : ℚ), fun k => (alternating r k : ℚ)} :
      Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {j | HasRationalOrderAtMost j (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0)
    (hb : GeometricObstruction.PositiveResidueBoundBelow (r-2)) :
    ProjectiveDegree (r-2) (scalarOperatorConnection (differentialCoefficients M)) ∧
    IsLeast {j | SmoothDegree j (scalarOperatorConnection (differentialCoefficients M))}
      (r-2) := by
  exact GeometricObstruction.seed_sharp_of_residue_bound hr hu hμ hM hl
    (seed_minimal_operator_projective hr hu hμ hM hl) hb

/-- Sharpness for both signs at exponents two and three. -/
theorem seed_sharp_small {r : ℕ} (hr : 2 ≤ r) (hr' : r ≤ 3)
    {u : ℕ → ℚ}
    (hu : u ∈ ({fun k => (ordinary r k : ℚ), fun k => (alternating r k : ℚ)} :
      Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {j | HasRationalOrderAtMost j (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0) :
    ProjectiveDegree (r-2) (scalarOperatorConnection (differentialCoefficients M)) ∧
    IsLeast {j | SmoothDegree j (scalarOperatorConnection (differentialCoefficients M))}
      (r-2) := by
  exact seed_sharp_of_residue_bound hr hu hμ hM hl
    (GeometricObstruction.positiveResidueBoundBelow_small (by omega))

section ActualCompactifications

open BoundaryResolution TorusHypersurface TorusProperDegree
attribute [local instance] ordinary_smooth alternating_smooth
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

/-- A least seed module at exponent at least two cannot come from
the scalar coefficient connection, which has a degree-zero model. -/
private theorem seed_nonscalar {r : ℕ} (hr : 2 ≤ r)
    {u : ℕ → ℚ}
    (hu : u ∈ ({fun k => (ordinary r k : ℚ), fun k => (alternating r k : ℚ)} :
      Set (ℕ → ℚ)))
    {μ : ℕ} (hμ : IsLeast {j | HasRationalOrderAtMost j (PowerSeries.mk u)} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (PowerSeries.mk u))
    (hl : M (Fin.last μ) ≠ 0) :
    ¬ (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (TorusResidue.scalarConnection («K» := K)) := by
  by_cases he : r = 2
  · subst r
    exact CentralBinomialGeometry.central_minimal_nonscalar hu hμ hM hl
  intro h
  have := MiddleDescent.positive_degree (r := r) (by omega) hu hμ hM hl
    (j := 0) (scalar_projective_degree_zero.subquotient h).smooth
  omega

/-- The actual ordinary scalar module occurs on the literal smooth
affine hypersurface, unconditionally, in degree n = r−2. -/
theorem ordinary_minimal_affine {n : ℕ}
    {μ : ℕ} (hμ : IsLeast {j | HasRationalOrderAtMost j (SeedSharp.primary (n+2))} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (SeedSharp.primary (n+2)))
    (hl : M (Fin.last μ) ≠ 0) :
    (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (@gaussManinConnection _ (Spec.map (CommRingCat.ofHom
        (algebraMap K (OrdinaryRing (n+1))))) (ordinary_scheme_smooth (n+1)) (n : ℤ)) := by
  have hG := SeedPropagation.minimal_operator_simple hμ
    (SeedPropagation.ordinary_simple (n+2) (by omega)) hM hl
  have hns := seed_nonscalar (r := n+2) (by omega)
    (u := fun k => (ordinary (n+2) k : ℚ)) (Set.mem_insert _ _) hμ hM hl
  have hf := TorusAmbientCohomology.ordinary_seed_hypersurface _ hG hns n
    (scalar_module_subquotient hμ hM hl)
  exact polar_to_coordinates (n+1) (ordinarySymbol (n+1)) (n : ℤ) hG hf

/-- Under the residue comparison the middle degree occurs on the
chosen resolution of the ordinary hypersurface itself. -/
theorem ordinary_minimal_on_resolution {n : ℕ}
    {μ : ℕ} (hμ : IsLeast {j | HasRationalOrderAtMost j (SeedSharp.primary (n+2))} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (SeedSharp.primary (n+2)))
    (hl : M (Fin.last μ) ≠ 0)
    (hb : GeometricObstruction.PositiveResidueBoundBelow n) :
    IsProjective (ordinaryClosureResolution n).resolved.toBase ∧
    SmoothOfRelativeDimension n (ordinaryClosureResolution n).resolved.toBase ∧
    (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (@gaussManinConnection _ (ordinaryClosureResolution n).resolved.toBase
        (ordinaryClosureResolution n).resolved.smooth (n : ℤ)) ∧
    IsLeast {j | SmoothDegree j (scalarOperatorConnection (differentialCoefficients M))} n := by
  have hG := SeedPropagation.minimal_operator_simple hμ
    (SeedPropagation.ordinary_simple (n+2) (by omega)) hM hl
  have hleast : IsLeast {j | SmoothDegree j
      (scalarOperatorConnection (differentialCoefficients M))} n :=
    (seed_sharp_of_residue_bound (r := n+2) (by omega)
      (u := fun k => (ordinary (n+2) k : ℚ)) (Set.mem_insert _ _) hμ hM hl hb).2
  refine ⟨(ordinaryClosureResolution n).resolved_projective,
    ordinary_modification_dimension n, ?_, hleast⟩
  exact (ordinaryClosureResolution n).resolved.simple_affine_in_ambient_of_minimal
    (OrdinaryRing (n+1)) (ordinaryClosureResolution n).over_base n hG
    (ordinary_minimal_affine (n := n) hμ hM hl) (fun _ hj h => hj.not_ge (hleast.2 h))

/-- The actual alternating scalar module occurs on the literal smooth
affine hypersurface, unconditionally, in degree n = r−2. -/
theorem alternating_minimal_affine {n : ℕ}
    {μ : ℕ} (hμ : IsLeast {j | HasRationalOrderAtMost j (SeedSharp.signedPrimary (n+2))} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (SeedSharp.signedPrimary (n+2)))
    (hl : M (Fin.last μ) ≠ 0) :
    (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (@gaussManinConnection _ (Spec.map (CommRingCat.ofHom
        (algebraMap K (AlternatingRing (n+1))))) (alternating_scheme_smooth (n+1)) (n : ℤ)) := by
  have hG := SeedPropagation.minimal_operator_simple hμ
    (SeedPropagation.alternating_simple (n+2) (by omega)) hM hl
  have hns := seed_nonscalar (r := n+2) (by omega)
    (u := fun k => (alternating (n+2) k : ℚ)) (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hμ hM hl
  have hf := TorusAmbientCohomology.alternating_seed_hypersurface _ hG hns n
    (scalar_module_subquotient hμ hM hl)
  exact polar_to_coordinates (n+1) (alternatingSymbol (n+1)) (n : ℤ) hG hf

/-- Under the residue comparison the middle degree occurs on the
chosen resolution of the alternating hypersurface itself. -/
theorem alternating_minimal_on_resolution {n : ℕ}
    {μ : ℕ} (hμ : IsLeast {j | HasRationalOrderAtMost j (SeedSharp.signedPrimary (n+2))} μ)
    {M : Fin (μ+1) → K} (hM : RationalOperatorAnnihilates M (SeedSharp.signedPrimary (n+2)))
    (hl : M (Fin.last μ) ≠ 0)
    (hb : GeometricObstruction.PositiveResidueBoundBelow n) :
    IsProjective (alternatingClosureResolution n).resolved.toBase ∧
    SmoothOfRelativeDimension n (alternatingClosureResolution n).resolved.toBase ∧
    (scalarOperatorConnection (differentialCoefficients M)).IsSubquotientOf
      (@gaussManinConnection _ (alternatingClosureResolution n).resolved.toBase
        (alternatingClosureResolution n).resolved.smooth (n : ℤ)) ∧
    IsLeast {j | SmoothDegree j (scalarOperatorConnection (differentialCoefficients M))} n := by
  have hG := SeedPropagation.minimal_operator_simple hμ
    (SeedPropagation.alternating_simple (n+2) (by omega)) hM hl
  have hleast : IsLeast {j | SmoothDegree j
      (scalarOperatorConnection (differentialCoefficients M))} n :=
    (seed_sharp_of_residue_bound (r := n+2) (by omega)
      (u := fun k => (alternating (n+2) k : ℚ)) (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hμ hM hl hb).2
  refine ⟨(alternatingClosureResolution n).resolved_projective,
    alternating_modification_dimension n, ?_, hleast⟩
  exact (alternatingClosureResolution n).resolved.simple_affine_in_ambient_of_minimal
    (AlternatingRing (n+1)) (alternatingClosureResolution n).over_base n hG
    (alternating_minimal_affine (n := n) hμ hM hl) (fun _ hj h => hj.not_ge (hleast.2 h))

end ActualCompactifications

end
end BinomialPowerSums.TorusProjectiveDegree
