import BinomialPowerSums

/-! # Manuscript entry points

The examples fix the exponent ranges, the target of the affine comparison,
and its behavior at a Laurent pole. The commands print the public statements.
-/

open BinomialPowerSums

/-! ## Uniform curvature and its sharp exponent -/
#check KatzProjective.common_lattices
#check KatzProjective.finite_dimensional
#check KatzProjective.free_model
#check GeometricObstruction.Ramified.Arithmetic.Model.integralBasis
#check GeometricObstruction.Ramified.Arithmetic.Model.reducedBasis
#check GeometricObstruction.Ramified.Arithmetic.Model.reducedEuler_leibniz
#check GeometricObstruction.Ramified.Arithmetic.Model.pCurvature_apply
#check Katz.gauss_manin_nilpotence
#check Katz.projective_nilpotence
#check Katz.eventual_nonzero
#check Katz.sharp_of_seed

/-! ## Proposition 11.3. Curvature of projective Gauss–Manin cohomology

The geometric application on the two specific resolutions is checked by
`geometry/Audit.lean` in the package containing resolution of singularities. -/
#check KatzCech.aug_quasiIso
#check KatzAbsolute.ordinaryIso
#check KatzAbsolute.ordinaryIso_deriv
#check KatzCoherent.Action.Coherent.finite
#check KatzOrder.restricted_order
#check KatzOrder.vertical_exists
#check KatzOrder.cartan_integral
#check Katz.Operators.divisible
#check Katz.Operators.finite_image
#check KatzProjective.absRow_diff
#check KatzProjective.projectClasses
#check KatzProjective.realized
#check KatzProjective.integral
#check KatzProjective.curvature
#check AffineComparison.projective_curvature_below

/-! ## Full images for every exponent, including the rank-one cases -/
#check SeedGalois.ordinary_all_unipotents
#check SeedGalois.alternating_all_unipotents
#check SeedGalois.ordinary_all_variation
#check SeedGalois.alternating_all_variation
#check SeedGalois.ordinary_classical_image
#check SeedGalois.alternating_classical_image
#check SeedGalois.ordinary_symplectic_conjugacy
#check SeedGalois.ordinary_orthogonal_conjugacy
#check SeedGalois.alternating_symplectic_conjugacy
#check SeedGalois.alternating_orthogonal_conjugacy
#check SeedGalois.nonsplit_at_radius
#check SeedGalois.Frame.split_at_larger_radius
#check SeedGalois.Frame.rank_one_at_place

/-! ## The independent actions on the joint field -/
#check JetProduct.homogeneous_product
#check JetProduct.local_inertia
#check JetProduct.PV.independentActions

/-! ## Theorems 1.5 and 12.1 with unrestricted labels -/
#check CompanionJets.Label.classicalImage_all
#check CompanionJets.independent_actions
#check CompanionJets.simultaneous_bases
#check CompanionJets.simultaneous_recurrences
#check CompanionJets.simultaneous_companions
#check CompanionJets.simultaneous_iff
#check CompanionJets.all_degree_steps
#check CompanionJets.prescribed_increments
#check CompanionJets.prescribed_independence
#check CompanionJets.prescribed_basis
#check CompanionJets.prescribed_trdeg
#check CompanionJets.shifted_basis
#check CompanionJets.shifted_steps
#check CompanionJets.observation_trdeg
#check CompanionJets.observation_increments
#check CompanionJets.observation_basis
#check CompanionJets.observation_independent

/-! ## Proposition 11.3. Scope of the positive-degree comparison -/
#check AffineComparison.affineEquiv_horizontal
#check AffineComparison.standard_pole_growth
#check AffineComparison.standard_seed_growth
#check AffineComparison.standard_seed_coordinates
#check AffineComparison.standard_seed_degree
#check AffineComparison.Logarithmic.Model.pole_reduction
#check AffineComparison.Logarithmic.HasModels.pole_bound
#check AffineComparison.PartialFractions.open_excludes
#check AffineComparison.etale_integral_neighbourhood
#check AffineComparison.standard_descent
#check AffineComparison.descend_projective
#check AffineComparison.sharp_of_projective
#check AffineComparison.sharp_of_standard
#check CompleteMixed.thirty_seven
#check GeometricObstruction.Ramified.Arithmetic.Cochains.divide
#check GeometricObstruction.Ramified.Arithmetic.Cochains.finiteImage_of_rows
#check GeometricObstruction.Ramified.Arithmetic.CochainModel.bound
#check GeometricObstruction.Ramified.Arithmetic.ProjectiveCochainsBelow.curvature

/-! ## Theorem 1.4. Pairings, full classical images and local criteria -/
#check SeedGalois.ordinary_seed_pairing
#check SeedGalois.alternating_seed_pairing
#check SeedGalois.GaloisProperties.orthogonal
#check SeedGalois.GaloisProperties.full_iff_variation
#check SeedGalois.ordinary_image_iff
#check SeedGalois.alternating_image_iff
#check SeedGalois.alternating_four_variation
#check SeedGalois.alternating_four_image
#check SeedGalois.ordinary_five_image
#check SeedGalois.Frame.compare_action
#check SeedGalois.Frame.simple_variation_equation
#check SeedGalois.CriticalEquation.variation
#check SeedGalois.ordinary_classical_of_critical
#check SeedGalois.alternating_classical_of_critical
#check SeedGalois.ordinary_classical_of_critical_small
#check SeedGalois.alternating_classical_of_critical_small
#check SeedGalois.ordinary_classical_of_critical_prime
#check SeedGalois.alternating_classical_of_critical_prime
#check SeedGalois.ordinary_classical_of_critical_semiprime
#check SeedGalois.ordinary_classical_of_critical_additional
#check OrthogonalClosure.all_axes
#check OrthogonalClosure.generated
#check UnipotentOrbit.of_mixed
#check SeedDual.simple_variation
#check SeedDual.half_integer_variation
#check SeedDual.integral_variation
#check SeedDual.critical_variation

/-! ## Theorem 1.5. Repeated companion indices -/
#check SignedComplete.strict_gap
#check SignedComplete.all_pairs
#check SignedComplete.extend
#check SignedComplete.schedule
#check SignedComplete.schedule_with_seeds
#check Coincident.DigitTangent.ordinary_iff_repeated
#check Coincident.DigitTangent.coordinates_over
#check Coincident.DigitTangent.rows_over_full_complement
#check Coincident.DigitTangent.Triples.rectangle
#check Coincident.DigitTangent.Triples.mixed_with_seeds
#check Coincident.DigitTangent.Triples.space_of_family
#check Coincident.DigitTangent.Triples.through_seven
#check Coincident.DigitTangent.Triples.through_seven_card
#check Coincident.DigitTangent.Triples.repeated_both_signs_with_seeds
#check Coincident.DigitTangent.Triples.Seven.independent
#check Coincident.DigitTangent.Triples.Seven.kept_count
#check Coincident.DigitTangent.Triples.Seven.all_count
#check Coincident.DigitTangent.Triples.Seven.trdeg_lower
#check Coincident.DigitTangent.Triples.Seven.trdeg_upper
#check Coincident.DigitTangent.Triples.Seven.trdeg_eq_iff

/-! ## Proposition 11.3. Arithmetic obstruction and comparison -/
#check GeometricObstruction.Ramified.Arithmetic.ordinary_unit_entry
#check GeometricObstruction.Ramified.Arithmetic.alternating_unit_entry
#check GeometricObstruction.Ramified.Arithmetic.exists_model
#check GeometricObstruction.Ramified.Arithmetic.FreeComparisonBelow
#check GeometricObstruction.Ramified.Arithmetic.seed_sharp_of_free_comparison
#check GeometricObstruction.Ramified.Arithmetic.Charts.boundary_curvature_exact
#check GeometricObstruction.Ramified.Arithmetic.Parameter.chart
#check GeometricObstruction.Ramified.Arithmetic.Restricted.cech_square
#check GeometricObstruction.Ramified.Arithmetic.Parameter.curve
#check GeometricObstruction.Ramified.Arithmetic.curve_matrixBound

/-! ## Theorem 12.1. Prescribed jets and the sharp upper bound -/
#check SeedGalois.GaloisProperties.rational_pairing
#check SeedGalois.GaloisProperties.initial_bound
#check SeedGalois.GaloisProperties.classical_relative
#check SeedGalois.ordinary_seed_dependence
#check SeedGalois.alternating_seed_dependence
#check SeedGalois.alternating_four_jets
#check SeedGalois.alternating_four_dependence
#check SeedGalois.ordinary_taylor_columns
#check SeedGalois.alternating_taylor_columns
#check CompanionJets.jet_basis_of_first_dependence
#check CompanionJets.le_relativeDepth_iff
#check CompanionJets.relativeDepth_transport
#check CompanionJets.alternating_four_seed_basis
#check CompanionJets.alternating_four_projective
#check CompanionJets.alternating_four_relativeDepth
#check CompanionJets.alternating_four_field_bounds
#check CompanionJets.alternating_four_full_iff
#check CompanionJets.classical_taylor_basis
#check CompanionJets.homogeneous_singleton_upper
#check CompanionJets.homogeneous_singleton_exact
#check CompanionJets.homogeneous_jets_independent
#check CompanionJets.TaylorColumns.relative_upper
#check CompanionJets.TaylorColumns.shifted_increments
#check CompanionJets.TaylorColumns.basis
#check CompanionJets.relativeDepth_le_prescribed
#check CompanionJets.jetField_trdeg_le_prescribed
#check CompanionJets.basis_inside_prescribed
#check CompanionJets.jetField_algebraic
#check CompanionJets.jetTuple_basis_iff
#check CompanionJets.relativeDepth_eq_of_lower_bound
#check CompanionJets.increments_iff_lower_bound
#check CompanionJets.prescribed_iff_trdeg
#check CompanionJets.degreeSteps_iff_lower_bound
#check CompanionJets.degreeSteps_iff_finiteJetIndependence

/-! ## Theorem 12.1. Four labels, mixtures and global bases -/
#check JetExtension.prescribed_independent
#check JetExtension.twenty_three_jet_basis
#check JetExtension.exact_steps
#check JetExtension.Mixtures.rank_formula
#check JetExtension.Mixtures.exact_increments
#check JetExtension.Mixtures.transcendence_basis
#check JetExtension.Mixtures.independent_jets
#check JetExtension.Infinite.with_companions
#check JetExtension.Infinite.with_last_companions
#check JetExtension.global_basis
#check JetExtension.global_steps

/-! ## Theorem 1.4 and Section 9. Formal solutions and the actual Galois action -/
#check SeedJordan.formal_monodromy
#check SeedGalois.ordinary_galois
#check SeedGalois.alternating_galois
#check SeedGalois.ordinaryOrigin_injective
#check SeedGalois.alternatingLocal_injective
#check SeedGalois.alternating_negative_determinant
#check SeedJordanQuadratic.ordinaryOrthogonalEquiv
#check SeedJordanQuadratic.alternatingOrthogonalEquiv
#check SeedGalois.ordinaryCubicEquiv
#check SeedGalois.alternatingCubicEquiv
#check SeedGalois.GaloisProperties.form_unique
#check SeedGalois.GaloisProperties.ordinary_symmetry
#check SeedGalois.GaloisProperties.alternating_symmetry
#check SeedGalois.Frame.unipotent_line
#check UnipotentOrbit.symplectic
#check UnipotentOrbit.of_large_block
#check SeedGalois.ordinary_prime_unipotents
#check SeedGalois.alternating_prime_unipotents
#check SeedGalois.ordinary_symplectic_iff
#check SeedGalois.alternating_symplectic_iff
#check SeedGalois.ordinary_prime_symplectic_iff
#check SeedGalois.ordinary_reflection
#check SeedGalois.alternating_reflection

/-! ## Theorem 1.5. Prescribed positive companions and ordinary quotients -/
#check SignedFreedom.signed
#check SignedFreedom.mixed
#check SignedFreedom.Tower.Later.repeated_with_seeds
#check SignedFreedom.signed_repeated_all
#check SignedFreedom.signed_schedule
#check SignedFreedom.signed_schedule_with_seeds
#check SignedFreedom.schedule_throughNine
#check SignedFreedom.complete_spaces
#check SignedFreedom.through_nine
#check SignedFreedom.through_nine_card
#check SignedFreedom.minimal_recurrences
#check SignedFreedom.Germs.algebraicIndependent_iff
#check SignedFreedom.Germs.relative_degree
#check Coincident.DigitTangent.separate
#check Coincident.DigitTangent.ratio_transfer
#check Coincident.DigitTangent.coordinates

/-! ## Proposition 11.3. Local monodromy after ramification -/
#check GeometricObstruction.Ramified.Square.normalForm_iff
#check GeometricObstruction.Ramified.hasFrameAt_iff
#check GeometricObstruction.Ramified.ordinary_least_index
#check GeometricObstruction.Ramified.alternating_least_index
#check GeometricObstruction.Ramified.ordinary_monodromy_iff
#check GeometricObstruction.Ramified.alternating_monodromy_iff
#check GeometricObstruction.Ramified.alternating_full_iff
#check GeometricObstruction.Ramified.alternating_ambient_even
#check GeometricObstruction.Ramified.seed_sharp_of_local_monodromy
#check GeometricObstruction.Ramified.seed_sharp_of_proper_bound

/-! ## Theorem 12.1. Higher derivatives, mixtures and simultaneous pairs -/
#check SeedMixture.inequivalent
#check SeedMixture.endomorphism
#check SeedMixture.field_eq_iSup
#check SeedMixture.exact_mixed_order
#check SeedMixture.all_bases_with_one
#check SeedMixture.all_canonical_with_one
#check SeedMixture.observed_rank
#check SeedMixture.initial_blocks
#check SeedMixture.recover_projections
#check SeedMixture.initial_generators
#check SeedMixture.Three.rank_formula
#check SeedMixture.Three.exact_increments
#check SeedMixture.Three.transcendence_basis
#check SeedMixture.seed_derivative_pair
#check SeedMixture.pair_with_all_others
#check SeedGalois.ordinary_homogeneous
#check SeedGalois.alternating_homogeneous
#check SeedGalois.ordinary_taylor_pair
#check SeedGalois.alternating_taylor_pair
#check SeedMixture.OddSeeds.relative_pair
#check SeedMixture.OddSeeds.simultaneous_pairs
#check SeedMixture.OddSeeds.pairs_with_remaining_jets
#check SeedMixture.OddSeeds.with_schedule
#check SeedMixture.OddSeeds.through_nine
#check SeedMixture.OddSeeds.mixed_rows
#check SeedMixture.OddSeeds.independent_sum
#check SeedMixture.OddSeeds.two_per_seed

/-! ## Quartic structure, factorial restoration, and the fifth-power affine group -/
#check SeedQuarticContinuation.formal_solution_eq_seed
#check SeedQuarticContinuation.seedSolutionSpan
#check SeedQuarticContinuation.representative_least_rational
#check SeedQuarticContinuation.representative_least_complex
#check SeedFactorialContinuation.restore_bijective
#check SeedFactorialContinuation.restore_intertwining
#check SeedFactorialContinuation.euler_falling_kernel_degree
#check SeedFactorialContinuation.restored_derivatives_solution
#check SeedBesselContinuation.bessel_iff_restored_geometric
#check SeedBesselContinuation.existsUnique_bessel_solution
#check SeedBesselContinuation.bessel_initial_values
#check QuarticSolutionField.fixed_iff_mem_base
#check QuarticSolutionField.representation_irreducible
#check QuarticSolutionField.actionMatrix_orthogonal
#check QuarticSolutionField.origin_variation_nilpotency
#check QuarticSolutionField.originTranslationHom_injective
#check QuarticSolutionField.exists_determinant_neg_one
#check Coincident.MixedTowerVariable.at_most_six
#check Coincident.MixedTowerVariable.uniform
#check Coincident.MixedNineSpaces.labels_independent
#check Coincident.MixedNineSpaces.through_six_and_signed_seven
#check Coincident.MixedNineSpaces.minimal_recurrences
#check FifthCompanionGalois.affineRepresentation_bijective
#check FifthCompanionGalois.differentialGaloisEquiv

/-! ## Mixed fields, shifted fifth-power bases, and projective filtrations -/
#check Coincident.MixedVariable.at_most_six
#check Coincident.MixedVariable.at_most_six_with_seeds
#check Coincident.MixedVariable.uniform
#check Coincident.MixedVariable.at_most_six_representatives
#check Coincident.MixedVariable.with_signed_tail
#check MatroidUniform.UniformIndependent.contractFinite
#check AlgebraicSelection.uniform_families_over_finite_field
#check CompanionUniformFiniteExtension.ordinary_over_finite_field
#check CompanionUniformFiniteExtension.alternating_over_finite_field
#check CompanionUniformFiniteExtension.ordinary_over_derivative_extension
#check CompanionUniformFiniteExtension.alternating_over_derivative_extension
#check FifthCompanionRepresentatives.twelve_shifted_jets_independent
#check FifthCompanionRepresentatives.shiftedTuple_transcendenceBasis
#check FifthCompanionRepresentatives.shiftedRationalEquiv
#check FifthPartialRepresentatives.shifted_jets_independent
#check FifthPartialRepresentatives.trdeg_eq_four_mul_card
#check FifthPartialRepresentatives.trdeg_eq_four_mul_germRank
#check FifthPartialRepresentatives.rational_field_of_germRank
#check FifthCompanionMixed.twelve_jets_with_mixed_towers
#check FifthCompanionMixed.mixed_towers_over_fifth_field
#check PeriodSubquotient.Connection.simple_constituent_filtration
#check PeriodSubquotient.boundedProjectiveConnection_iff_simple_constituents

/-! ## Continuation: individual companion indices and the complete fifth-power basis -/
#check Coincident.OrdinaryVariable.variable_positive_indices
#check Coincident.OrdinaryVariable.variable_positive_indices_and_all_seeds
#check Coincident.SignedPrescribed.actual_prescribed_at_most_six
#check Coincident.SignedPrescribed.actual_prescribed_at_most_six_with_seeds
#check Coincident.SignedPrescribed.actual_prescribed_at_most_six_variable_indices
#check Coincident.SignedPrescribed.actual_prescribed_at_most_six_variable_indices_with_seeds
#check Coincident.SignedPrescribed.uniform_actual_variable_indices
#check Coincident.SignedPrescribed.actual_sextuple_with_uniform_tail
#check Coincident.SignedPrescribed.actual_sextuple_uniform_tail_variable_indices
#check Coincident.SignedPrescribed.actual_sextuple_uniform_tail_variable_indices_with_seeds
#check Coincident.SignedPrescribed.actual_sextuple_with_ordinary_tower
#check FifthCompanionJets.twelve_laurent_jets_independent
#check FifthCompanionJets.candidateTuple_transcendenceBasis
#check FifthCompanionJets.trdeg_twelve
#check FifthCompanionJets.fieldRationalEquiv
#check FifthCompanionJets.relativeDepth_eq_four
#check FifthCompanionJets.prescribed_increments
#check FifthCompanionJets.prescribed_transcendenceBasis
#check FifthCompanionTranslations.tuple_transcendenceBasis
#check FifthCompanionTranslations.relative_trdeg_eight
#check FifthCompanionTranslations.relativeRationalEquiv
#check FifthCompanionRepresentatives.twelve_jets_independent
#check FifthCompanionRepresentatives.initialTuple_transcendenceBasis
#check FifthCompanionRepresentatives.trdeg_twelve
#check FifthCompanionRepresentatives.rationalEquiv
#check FifthCompanionRepresentatives.minimal_recurrence_basis
#check FifthCompanionRepresentatives.minimal_recurrence_generates
#check FifthCompanionRepresentatives.minimal_recurrence_trdeg

/-! ## Theorem 1.1.1. Least orders and leading characteristic polynomials -/
example (r : ℕ) (hr : 0 < r) :
    HasLeastRecurrenceOrder (fun n ↦ (ordinary r n : ℂ)) ((r + 1) / 2) :=
  ordinary_least_order r hr

example (r : ℕ) (hr : 2 ≤ r) :
    HasLeastRecurrenceOrder (fun n ↦ (alternating r n : ℂ)) (r / 2) :=
  alternating_least_order hr

#check ordinary_least_order
#check alternating_least_order
#check ordinary_characteristic_dvd
#check alternating_characteristic_dvd
#check ordinary_minimal_characteristic
#check alternating_minimal_characteristic
#check Characteristic.integral_trigonometric_characteristics
#check alternating_six_spectrum
#check alternating_six_characteristic_dvd

/-! ## Theorem 1.1.2. Monic irreducible generators -/
#check PrincipalAnnihilator.ordinary
#check PrincipalAnnihilator.alternating
#check PrincipalAnnihilator.IsPrincipal.unique_on_solution
#check ordinary_principal_solution_space
#check alternating_principal_solution_space

/-! ## Theorem 1.2.1. Rational solutions and arithmetic -/
#check AperyConstants.ordinary_apery_limit
#check AperyConstants.alternating_apery_limit
#check AperySpace.ordinaryPeriodIsomorphism_tendsto
#check AperySpace.alternatingPeriodIsomorphism_tendsto
#check AperySpace.ordinary_minimal_solution_iff
#check AperySpace.alternating_minimal_solution_iff
#check AperySpace.ordinary_minimal_degree_growth
#check AperySpace.alternating_minimal_degree_growth
#check MinimalArithmetic.ordinary_bounded
#check MinimalArithmetic.alternating_bounded
#check MinimalArithmetic.ordinary_diagonal
#check MinimalArithmetic.alternating_diagonal
#check MinimalArithmetic.ordinary_lattice
#check MinimalArithmetic.alternating_lattice
#check latticeDenominator_eq_bernoulli_den
#check Companions.choose_primePower_blocks
#check Companions.ordinarySeries_shifted_primePower
#check Companions.alternatingSeries_shifted_primePower
#check Companions.ordinaryCompanion_shifted_primePower_valuation
#check Companions.alternatingCompanion_shifted_primePower_valuation
#check Franel.casoratian
#check Franel.integer_solutions_iff
#check Franel.secondary_commonDenominator_odd_exponent
#check Franel.solution_commonDenominator
#check Franel.primary_quadratic_transformation
#check Franel.secondary_quadratic_trace
#check Franel.secondary_twoIntegral
#check Franel.secondary_commonDenominator_exact
#check Franel.solution_commonDenominator_exact

/-! ## Theorem 1.3.1. Exact grade and order of a rational differential operator -/
#check MinimalArithmetic.ordinary_grade_and_growth
#check MinimalArithmetic.alternating_grade_and_growth
#check AperySpace.ordinary_minimal_rational_differential_order
#check AperySpace.alternating_minimal_rational_differential_order
#check AperySpace.ordinary_least_rational_differential_order
#check AperySpace.alternating_least_rational_differential_order
#check DifferentialBound.EulerEquation.ordinary_seed
#check DifferentialBound.EulerEquation.alternating_seed
#check DifferentialBound.EulerEquation.mul_first_difference_dvd
#check DifferentialBound.RationalOperatorAnnihilates.ordinary_seed
#check DifferentialBound.RationalOperatorAnnihilates.alternating_seed
#check DifferentialBound.EulerEquation.ordinary_indicial_divisor
#check DifferentialBound.EulerEquation.alternating_indicial_divisor
#check DifferentialBound.exists_representative_first_difference
#check Franel.cubic_differential_order_le_three
#check Franel.cubic_least_differential_order
#check HarmonicPeriods.companion_rational_periods
#check HarmonicPeriods.ordinary_minimal_rational_periods
#check HarmonicPeriods.alternating_minimal_rational_periods
#check HarmonicPeriods.alternating_original_variable_period
#check HarmonicPeriods.alternating_minimal_original_variable_periods
#check HarmonicPeriods.hasDerivAt_rational_block_integral
#check HarmonicPeriods.iteratedDeriv_rational_block_integral
#check HarmonicPeriods.integral_exteriorDerivative_torus_cube_eq_zero
#check HarmonicPeriods.alternating_regular_block_differentiable

/-! ### Degree-zero smooth proper models -/
#check CentralBinomialGeometry.cover_smooth_proper
#check ExponentOneGeometry.identity_smooth_proper
#check ExponentOneGeometry.ordinary_one_geometric_origin
#check CentralBinomialGeometry.deRhamH0Equiv_horizontal
#check CentralBinomialGeometry.deRhamH0_expansion
#check CentralBinomialGeometry.Realized.deRhamH0
#check CentralBinomialGeometry.deRhamH0_eq_univ
#check CentralBinomialGeometry.ordinary_two_geometric_origin
#check CentralBinomialGeometry.alternating_two_geometric_origin
#check CentralBinomialGeometry.Realized.rational_annihilator

/-! ### Affine relative de Rham comparison for both families -/
#check HarmonicPeriods.ordinary_minimal_original_variable_periods
#check RelativeTopDeRham.cotangent_coord_D
#check RelativeTopDeRham.smooth_faceStratum
#check RelativeFaces.localized_exact
#check RelativeFormFaces.matchingEquiv
#check RelativeCone.kernelConeEquiv
#check RelativeCone.affineTopConeEquiv_horizontal
#check RelativeTopDeRham.kaehlerExteriorD_coordinate_wedge
#check RelativeTopDeRham.affineTopCohomologyEquiv_horizontal
#check RelativeTopDeRham.pointCohomologyEquiv_horizontal
#check RelativeTopDeRham.affineTopCohomologyEquiv
#check RelativeTopDeRham.affineRelativeD_horizontal
#check RelativeTopDeRham.FixedFiber.normalizedPeriod_rationalTopClass_block
#check HarmonicPeriods.normalizedPeriod_blockJet
#check HarmonicPeriods.block_deRham_horizontal_surjection
#check HarmonicPeriods.HasOriginalVariablePeriodsOn.representative_jets
#check HarmonicPeriods.ordinary_minimal_affine_quotient
#check HarmonicPeriods.alternating_minimal_affine_quotient
#check HarmonicPeriods.HasAffinePeriodQuotientOn.serre_reduction
#check DifferentialBound.ker_formalJetMap_eq_representative
#check DifferentialBound.ordinary_formal_deRham
#check DifferentialBound.alternating_formal_deRham

/-! ### The minimal scalar operator and its Laurent and meromorphic realizations -/
#check DifferentialBound.existsUnique_monic_of_least
#check DifferentialBound.minimalDerivativeBasis_apply
#check DifferentialBound.finrank_formalJetMap_range_of_least
#check DifferentialBound.exists_monic_principal_differential_annihilator
#check DifferentialBound.ordinary_differential_right_factor
#check DifferentialBound.alternating_differential_right_factor
#check DifferentialBound.minimalOperatorEquiv_horizontal
#check DifferentialBound.minimalOperator_period_quotient
#check DifferentialBound.finrank_minimalOperatorQuotient
#check HarmonicPeriods.formalGermEquivAt_operator
#check HarmonicPeriods.formalGermEquivAt_horizontal
#check DifferentialBound.HasAffineLaurentRealization.serre_reduction

section
open DifferentialBound FactorCriterion

example {r d : ℕ} (hr : 2 ≤ r) (Q : Fin (d + 1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0) (hm : HasLeastRecurrenceOrder (fun n ↦ (ordinary r n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (ordinary r n : ℂ))) (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    HasAffineLaurentRealization (r - 1) ((r + 1) / 2) u :=
  ordinary_laurent_deRham hr Q hl hm hf u hu

example {r d : ℕ} (hr : 2 ≤ r) (Q : Fin (d + 1) → RatFunc ℂ)
    (hl : Q (Fin.last d) ≠ 0) (hm : HasLeastRecurrenceOrder (fun n ↦ (alternating r n : ℂ)) d)
    (hf : Ann Q (fun n ↦ (alternating r n : ℂ))) (u : ℕ → ℚ) (hu : Ann Q (fun n ↦ (u n : ℂ))) :
    HasAffineLaurentRealization (r - 1) (r / 2) u :=
  alternating_laurent_deRham hr Q hl hm hf u hu

example (f : LaurentSeries ℚ) :
    (CentralBinomialGeometry.expansionDerivative f).coeff (-2) = -f.coeff (-1) := by
  rw [CentralBinomialGeometry.coeff_expansionDerivative]
  norm_num

example : IsLeast {k | HasRationalOrderAtMost k (0 : PowerSeries ℚ)} 0 := by
  refine ⟨⟨fun _ ↦ 1, ⟨0, one_ne_zero⟩, ?_⟩, fun _ _ ↦ Nat.zero_le _⟩
  simp

end

/-! ### Local residue computations and reduction to proper strata -/
#check TorusResidue.normalizedPeriod_logarithmicDensity
#check ProductLogResidue.residue_exact
#check ProductLogResidue.residue_horizontal
#check ProductLogResidue.homotopy_identity
#check ProductLogResidue.laurentCotangentSplit_D_C_mul_T
#check ProductLogResidue.laurentOneFormCoefficients
#check ProductLogResidue.normalLogCoefficient_dlog
#check ProductLogResidue.range_D_eq_ker_normalResidue
#check ProductLogResidue.normalTwoForms_subsingleton
#check ProductLogResidue.normalResidueEquiv
#check ProductLogResidue.Laurent.includeLog_tensors
#check ProductLogResidue.Laurent.homotopy_identity
#check ProductLogResidue.Laurent.homotopy_horizontal
#check ProductLogResidue.Laurent.logOpenCohomologyEquiv_mk
#check ProductLogResidue.Laurent.logOpenCohomologyEquiv_horizontal
#check ProductLogResidue.Laurent.degreeZero_boundaries
#check PeriodSubquotient.spectralSequence_filtered_abutment
#check PeriodSubquotient.SerreClosed.corrected_period_sum

/-! ## Affine sheaf comparison, distinguished covers and split logarithmic charts -/
#check AffineRegular.chartGlobalComplexIso
#check AffineRegular.chartGlobal_horizontal
#check AffineCech.polar_augmented_total_exact
#check AffineCech.parameter_vertical
#check FaceStratumDeRham.stratumKaehlerFormEquiv
#check FaceStratumDeRham.stratumExteriorD_restrict
#check RelativeTopDeRham.block_smoothProperCompactification
#check RelativeTopDeRham.face_smoothProperCompactification
#check ProductLogResidue.Iterated.polarRelativeLogComparison_horizontal
#check AffineRegular.exact_finite_standard_primitives
#check AffineCechLifting.chart_epi_sections
#check AffineCechLifting.chart_isZero_rightDerived_one
#check AffineRegular.openTopComparison
#check AffineRegular.isIso_chartCohomologyComparison_zero
#check AffineRegular.isIso_chartCohomologyComparison_one
#check AffineCechLifting.chart_isZero_rightDerived_principal
#check AffineRegular.isIso_chartDerivedSectionsComparison
#check AffineRegular.isIso_chartCohomologyComparison
#check AffineRegular.isIso_openTopComparison
#check HarmonicPeriods.ordinary_minimal_derived_period_quotient
#check HarmonicPeriods.alternating_minimal_derived_period_quotient
#check RelativeSheafCech.augmentedCohomology_subsingleton
#check RelativeSheafCech.totalD_horizontal
#check HarmonicPeriods.ordinary_minimal_sheaf_period_reduction
#check HarmonicPeriods.alternating_minimal_sheaf_period_reduction
#check HarmonicPeriods.ordinary_minimal_global_period_quotient
#check HarmonicPeriods.alternating_minimal_global_period_quotient
#check FaceStratumCech.exact_rows
#check HarmonicPeriods.ordinary_minimal_face_period_quotient
#check HarmonicPeriods.alternating_minimal_face_period_quotient
#check FaceStratumCech.diagonalTotalIso_relative
#check FaceStratumCech.relativeToTotal_quasiIso
#check FaceStratumCech.closedFace_augmented_total_exact
#check FaceStratumCech.relativeFaceDegreeZeroEquiv
#check FaceStratumCech.relativeFaceCohomologyEquiv_horizontal
#check FaceStratumCech.affineRelativeFaceCohomologyEquiv
#check FaceStratumCech.affineRelativeFaceCohomologyEquiv_horizontal
#check FaceStratumCech.openTopFaceEquiv_horizontal
#check FaceStratumCech.pointOpenTopFaceEquiv_horizontal
#check RelativeTopDeRham.faceClosure_linear
#check RelativeTopDeRham.faceClosure_smooth
#check RelativeTopDeRham.faceClosure_pullback
#check LogBoundary.weight_change
#check LogBoundary.wedge_changes_mem_lower
#check LogBoundary.exteriorPullback_weight_unit_change
#check LogBoundary.contraction_weight
#check LogBoundary.cartan_closed_weight
#check LogBoundary.weightGradedD_squared
#check LogBoundary.lineGradedResidueEquiv
#check DixonElliptic.minimal_alternating_three_period
#check DixonElliptic.Affine.class_picardFuchs
#check DixonElliptic.FormalResidue.pairing_horizontal
#check DixonElliptic.FormalResidue.cyclic_invariantClass
#check DixonElliptic.FormalResidue.pairing_invariantClass
#check DixonElliptic.FormalResidue.minimal_alternating_three_pairing

/-! ## The face filtration, the parameter connection and the cubic model -/
#check FaceStratumCech.faceHConnection_mem_of_open_strata
#check HarmonicPeriods.ordinary_minimal_open_stratum_reduction
#check HarmonicPeriods.alternating_minimal_open_stratum_reduction
#check ParameterCotangent.split
#check ParameterCotangent.katzOda_any_lift
#check ProductLogResidue.Iterated.Strata.iteratedResidue_d
#check ProductLogResidue.Iterated.Strata.iteratedResidue_horizontal
#check ProductLogResidue.Iterated.Strata.exteriorResidue
#check LogBoundary.divisorGradedResidueEquiv
#check DixonElliptic.ProjectiveModel.smooth_proper
#check DixonElliptic.FullAffine.invariantForm_unique
#check DixonElliptic.FullAffine.value_transition

#check ProjectiveCube.stratum_compactification
#check ProjectiveCube.opposite_faces_empty
#check FaceStratumDeRham.basicKaehlerForms_restrict
#check ParameterCotangent.cotangent_short_exact
#check ParameterCotangent.d_wedgeDz
#check ParameterCotangent.katzOda_closed
#check LogBoundary.SplitDivisor.gradedResidueEquiv_d
#check LogBoundary.SplitDivisor.residue_laurentLie
#check LogBoundary.liftAction_overlap_mod_lower

#check ProjectiveCube.coordinateStratum
#check BoundaryResolution.complementIso_over
#check BoundaryResolution.liftedOpen_affine_preimage
#check AffineKatzOda.connectingClass_eq_parameter
#check AffineKatzOda.openTop_connectingClass
#check CartierFrameResidue.numerator_range
#check CartierFrameResidue.residue_d
#check LogBoundary.SplitDivisor.logarithmic_homotopy
#check LogBoundary.SplitDivisor.gradedConnection_horizontal
#check StratumStalk.quasiIso_iff_stalk
#check HarmonicPeriods.ordinary_minimal_open_stratum_hypercohomology_reduction
#check HarmonicPeriods.alternating_minimal_open_stratum_hypercohomology_reduction
#check DerivedOpenDirectImage.comparison
#check SmoothParameterLift.exists_derivation
#check KaehlerLie.Lift.differential_horizontal
#check AffineRegular.chartParameter_derivedComparison
#check AffineRegular.restrictHypercohomologyIso
#check CartierFrameResidue.Frame.ofParameters
#check CartierFrameResidue.residueSequence_shortExact
#check CartierFrameResidue.intrinsicResidue_d
#check CartierLogLocalization.comparison
#check LogBoundary.PoleOrder.affine_crossing_comparison
#check UniversalExterior.faceSheafComplexIso
#check UniversalExterior.faceStructureHyperIso
#check FaceStratumDeRham.stratumHyperConnection_katzOda
#check HarmonicPeriods.ordinary_minimal_katzOda_derived_period_quotient
#check HarmonicPeriods.alternating_minimal_katzOda_derived_period_quotient
#check CartierCrossing.canonicalComparison
#check CartierCrossing.canonicalComparisonZero
#check LogBoundary.divisorialWeight_eq_primeEquations
#check CrossingResidue.coefficientResidueEquiv
#check CartierFrameResidue.intrinsicResidue_independent
#check AffineDirectImage.isIso_stratum_directImage_over_affine
#check AffineDirectImage.directHypercohomologyIso
#check DivisorialLog.weightComplex
#check DivisorialLog.transition_inclusion
#check DivisorialLog.term_stabilizes
#check DivisorialLog.fullToPunctured
#check DivisorialLog.member_iff_generator
#check DivisorialLog.ringWeight_eq_finiteChart
#check CartierCrossing.canonical_quasiIso
#check CartierCrossing.flatGradedFaceForms
#check UniversalExterior.absoluteRelativeProjection
#check DixonElliptic.Affine.canonicalInvariantClass_ne_zero
#check DixonElliptic.ProperCech.rationalRepresentative
#check CrossingResidue.exteriorResidueEquiv
#check CartierFrameResidue.intrinsicResidue_changedEquation
#check DixonElliptic.Affine.properInvariantClass_ne_zero
#check KaehlerLie.cechLifts

/-! ## Theorem 1.3.1. Horizontal residues and the open complement

The specialization to the resolved faces is checked in the geometry build.
-/
#check ParameterCotangent.gaussManinConnection
#check DivisorialLog.globalResidueIso
#check DivisorialLog.stratum_deriv
#check DivisorialLog.simultaneous_residue_horizontal
#check DivisorialLog.log_property
#check DivisorialLog.RingComplex.open_property
#check FaceStratumDeRham.openFaceComplexIso_horizontal
#check PeriodSubquotient.geometricConnection_iff

/-! ## Appendix A. An actual summation certificate for every minimal recurrence -/
#check RationalCertificate.ordinary_certificate
#check RationalCertificate.normalized_alternating_certificate

/-! # Binomial power sums, monodromy and arithmetic (revised numbering) -/

/-! ## Sections 9 and 10. Tensor chains and the differential system -/
#check TensorChains.swap_chain
#check TensorChains.lower_chain_top
#check TensorChains.lower_chain_zero
#check TensorChains.rank_full_power
#check TensorChains.rank_symmetric_power
#check TensorChains.rank_full
#check TensorChains.rank_symmetric
#check TensorChains.reduced_step
#check TensorChains.reduced_transfer
#check TensorChains.ordinary_entry
#check TensorChains.alternating_even_entry
#check TensorChains.alternating_odd_entry
#check TensorChains.order_of_closed_system
#check TensorChains.rank_ordinary
#check TensorChains.rank_alternating
#check TensorChains.ordinary_order_upper
#check TensorChains.signed_order_upper
#check TensorChains.alternating_order_upper

/-! ## Cubic seed orders -/
#check Franel.cubic_seed_least_differential_order

/-! ## Dixon cubic -/
#check DixonElliptic.least_rational_order_two
#check DixonElliptic.ProperCech.minimal_module

/-! ## Truncated lengths -/
#check ChainDimensions.tensor_sum
#check ChainDimensions.symmetric_sum

/-! ## Proposition 11.1. Rational output and the minimal equation -/
#check DifferentialBound.ordinary_eulerEquation_of_tail
#check DifferentialBound.alternating_eulerEquation_of_tail
#check DifferentialBound.ordinary_rationalOutput_transfer
#check DifferentialBound.alternating_rationalOutput_transfer
#check DifferentialBound.logarithmicLift_product
#check DifferentialBound.InhomogeneousFormula
#check DifferentialBound.ordinary_inhomogeneous_formula
#check DifferentialBound.alternating_inhomogeneous_formula
#check DifferentialBound.hasComplexOrderAtMost_iff
#check DifferentialBound.InhomogeneousFormula.complex_principal
#check DifferentialBound.InhomogeneousFormula.complex_orders
#check DifferentialBound.ordinary_exactExpansion
#check DifferentialBound.alternating_exactExpansion
#check DifferentialBound.InhomogeneousFormula.zero_iff_canonical
#check DifferentialBound.InhomogeneousFormula.central_cases
#check DifferentialBound.InhomogeneousFormula.self_adjoint_cases
#check DifferentialBound.InhomogeneousFormula.franel_cases
#check DifferentialBound.InhomogeneousFormula.dixon_cases

/-! ## Proposition 11.3. Subquotients and cohomological degree -/
#check PeriodSubquotient.variation_power_top
#check PeriodSubquotient.Connection.Simple.gaussManinSubquotient
#check PeriodSubquotient.Connection.Simple.middle_degree_of_residues
#check PeriodSubquotient.Connection.HasLongBlock.minimal_degree

/-! ## Geometric applications -/
#check CentralBinomialGeometry.cover_projective
#check CentralBinomialGeometry.seed_least_order_one
#check CentralBinomialGeometry.two_minimal_operator_realization

/-! ## Theorems 1.5 and 12.1. Transcendence bases and the independence criterion -/
#check CompanionJets.initial_derivatives_basis
#check CompanionJets.joint_initial_independent
#check CompanionJets.all_bases_of_finite_jets
#check CompanionJets.DegreeSteps.transcendence_basis
#check CompanionJets.DegreeSteps.finite_jets
#check CompanionJets.DegreeSteps.all_bases
#check CompanionJets.DegreeSteps.all_selected
#check CompanionJets.DegreeSteps.all_labels
#check CompanionJets.all_minimal_recurrences
#check CompanionJets.full_translation_space
#check CompanionJets.correction_mod_kernel
#check CompanionJets.Increments.basis
#check CompanionJets.alternating_band
#check CompanionJets.DegreeSteps.trdeg_eq
#check CompanionJets.leadingValue_injOn
#check CompanionJets.binomial_product
#check CompanionJets.simultaneous_product
#check CompanionJets.stabilizer_drop

/-! ## Transcendence degree calculation -/
#check CompanionJets.Label.total_depth

/-! ## Theorem A.3. Cofactor estimates and the degree formulas -/
#check Cofactor.degree_ordinary_even
#check Cofactor.degree_ordinary_odd
#check Cofactor.degree_alternating_even
#check Cofactor.degree_alternating_odd
#check Cofactor.det_degree_le
#check Cofactor.cancel_row_factors
#check Cofactor.reduced_minor
#check Cofactor.pow_dvd_det_of_surjection
#check Cofactor.cofactor_dvd
#check Cofactor.localEval_delta
#check Cofactor.localEval_onto
#check Cofactor.centered_cofactor_dvd
#check Cofactor.centered_minor_estimate
#check Cofactor.centered_kernel

/-! ## Proposition A.4. First nonzero coefficient -/
#check NegativeRow.sparse_multiplicity
#check NegativeRow.initial_coefficient

/-! ## Proposition A.4. Determinants of partial products -/
#check PositiveProductMinors.det_pos

/-! ## Polynomial certificates and primitive factors -/
#check RationalCertificate.RowIdentity.primitive_factor_dvd
#check RationalCertificate.ordinary_polynomial_certificate
#check RationalCertificate.alternating_polynomial_certificate
#check RationalCertificate.ordinary_bidegree
#check RationalCertificate.alternating_bidegree
#check RationalCertificate.PolynomialCertificate.reduced
#check RationalCertificate.RowIdentity.factor_dvd_iff
#check RationalCertificate.RowIdentity.lower_shifts
#check RationalCertificate.RowIdentity.negative_row_iff
#check RationalCertificate.PolynomialCertificate.negative_product

/-! ## Proposition 11.3. Exponent two on the actual hypersurfaces -/
#check CentralBinomialGeometry.Torus.ordinary_hypersurface
#check CentralBinomialGeometry.Torus.signed_hypersurface
#check CentralBinomialGeometry.Torus.middle_two

/-! ## Degree-zero de Rham comparison -/
#check EtaleFieldGaussManin.fieldEquiv
#check EtaleFieldGaussManin.fieldEquiv_deriv

/-! ## Finite spectra and point evaluations -/
#check PeriodSubquotient.ProjectiveDegree.subquotient
#check PeriodSubquotient.finite_field_projective
#check PeriodSubquotient.fieldH0_projective
#check PeriodSubquotient.fieldH0_monodromy
#check PeriodSubquotient.Connection.DetectedOnAffineCharts
#check PeriodSubquotient.Connection.DetectedOnAffineCharts.separates
#check PeriodSubquotient.Connection.SeparatedByFinitePoints.algebraic
#check PeriodSubquotient.fieldH0_solution_algebraic

/-! ## Affine charts -/
#check AffineZeroEvaluation.algebraic_of_closed
#check AffineZeroEvaluation.isUnit_of_closed
#check AffineZeroEvaluation.finite_of_closed
#check AffineZeroEvaluation.exists_evaluation
#check AffineZeroEvaluation.detected
#check AffineZeroEvaluation.finite_hypercohomology_zero
#check AffineZeroEvaluation.higher_seeds_exclude_affine_degree_zero
#check AffineZeroEvaluation.higher_seeds_exclude_degree_zero_of_restrictions

/-! ## Degree-zero exclusions for the binomial series -/
#check CentralBinomialGeometry.two_projective_minimal
#check CentralBinomialGeometry.higher_seeds_exclude_degree_zero_of_charts
#check CentralBinomialGeometry.ordinary_finite_spectrum_iff
#check CentralBinomialGeometry.alternating_finite_spectrum_iff
#check CentralBinomialGeometry.higher_seeds_exclude_finite_spectra

/-! ## Theorem 1.5. Prime denominators and simultaneous independence -/
#check PrimeJet.Jump.transcendental
#check PrimeJet.Row.jump
#check PrimeJet.Row.transcendental
#check PrimeJet.companion_transcendental
#check PrimeJet.rows_independent_over
#check PrimeJet.rows_independent
#check PrimeJet.companions_independent
#check PrimeJet.seeds_and_rows
#check PrimeJet.increment_positive
#check PrimeJet.single_label_positive

/-! ## Lucas congruences and the first-order obstruction -/
#check LucasRelations.linear_transfer_int
#check LucasRelations.descend
#check LucasRelations.seed_cartier
#check LucasRelations.ordinary_digits
#check LucasRelations.alternating_digits
#check LucasRelations.rational_quotient
#check LucasRelations.Digits.power_relation
#check LucasRelations.seed_wronskian
#check LucasRelations.no_order_one
#check LucasRelations.ordinary_no_order_one
#check LucasRelations.alternating_no_order_one
#check LucasRelations.ordinary_no_complex_order_one
#check LucasRelations.alternating_no_complex_order_one
#check LucasRelations.Digits.transcendental
#check LucasRelations.ordinary_transcendental
#check LucasRelations.alternating_transcendental

/-! ## Theorem 1.5. Arbitrary bases at one label and across two families -/
#check LucasRelations.seed_transcendental
#check LucasRelations.companions_independent
#check LucasRelations.representatives_independent
#check LucasRelations.minimal_basis
#check LucasRelations.descend_pair
#check LucasRelations.independent_of_quotients
#check LucasRelations.ordinary_dixon_seeds
#check LucasRelations.combine_bases
#check LucasRelations.pair_bases

/-! ## Theorem 12.1. Bounds, finite generation and bases using actual relative degrees -/
#check CompanionJets.common_jet_equation
#check CompanionJets.jet_equation
#check CompanionJets.boundedJets_generate
#check CompanionJets.width_le_jetField_trdeg
#check CompanionJets.jetField_trdeg_le
#check CompanionJets.singleton_jetField_bounds
#check CompanionJets.companion_trdeg_le
#check CompanionJets.relativeDepth
#check CompanionJets.relativeDepth_increments
#check CompanionJets.relativeDepth_le
#check CompanionJets.finite_relative_basis
#check CompanionJets.Increments.enumerated_basis
#check CompanionJets.relative_basis
#check CompanionJets.enumerated_basis
#check CompanionJets.cubic_lengths
#check CompanionJets.global_cubic_lengths
#check CompanionJets.singleton_relativeDepth_pos
#check CompanionJets.singleton_enumerated_lengths
#check CompanionJets.singleton_relative_basis
#check CompanionJets.ordinary_cubic_relativeDepth
#check CompanionJets.alternating_cubic_relativeDepth

/-! ## Unconditional results for infinite collections -/
#check PrimeJet.trdeg_le_countable
#check PrimeJet.infinite_trdeg
#check PrimeJet.all_trdeg
#check PrimeJet.extend_cubes
#check PrimeJet.tail_exponents
#check PrimeJet.all_exponents

/-! ## Cubic equations, logarithmic derivatives and the Wronskian -/
#check PrimeJet.slow_growth_transcendental
#check PrimeJet.riccati_primitive
#check PrimeJet.zero_residue
#check PrimeJet.cubic_transcendental
#check PrimeJet.cubic_initial_jets
#check PrimeJet.W_jump
#check PrimeJet.W_transcendental
#check PrimeJet.cubic_companion_jets
#check PrimeJet.cubic_all_jets
#check PrimeJet.cubic_singleton_basis
#check PrimeJet.cubic_singleton_trdeg

/-! ## Alternating cubic -/
#check PrimeJet.Dixon.cubic_initial_jets
#check PrimeJet.Dixon.cubic_generates
#check PrimeJet.Dixon.cubic_transcendence_basis
#check PrimeJet.Dixon.cubic_singleton_trdeg
#check PrimeJet.Dixon.jets_over_outer

/-! ## The six cubic entries -/
#check PrimeJet.cubic_six

/-! ## Theorem 12.1 for both cubic labels simultaneously -/
#check PrimeJet.CubicPair.generates
#check PrimeJet.CubicPair.transcendence_basis
#check PrimeJet.CubicPair.trdeg
#check PrimeJet.CubicPair.arbitrary_bases
#check PrimeJet.CubicPair.minimal_recurrences

/-! ## Proposition 11.3. Arbitrary smooth varieties and the alternating cubic -/
#check MiddleDescent.finite_and_detected
#check MiddleDescent.degree_zero_monodromy
#check MiddleDescent.open_monodromy_below_one
#check MiddleDescent.higher_seeds_exclude_degree_zero
#check MiddleDescent.higher_seeds_positive_degree
#check MiddleDescent.smooth_zero_iff
#check MiddleDescent.cubic_lower_bound
#check DixonElliptic.SignedTorus.signed_cubic_compactification
#check DixonElliptic.SignedTorus.signed_cubic_residue
#check DixonElliptic.SignedTorus.residue_spans
#check DixonElliptic.SignedTorus.signed_residue_class
#check DixonElliptic.Affine.alternating_three_projective_minimal
#check DixonElliptic.Affine.monicEquation_projective
#check DixonElliptic.Affine.monicEquation_unique
#check DixonElliptic.Affine.proper_invariant_jets

/-! ## Theorem 1.5. Simultaneous seed values and repeated positive stages -/
#check LucasRelations.family_independent_iff
#check LucasRelations.alternating_upper
#check LucasRelations.seed_family_independent
#check LucasRelations.seeds_independent
#check PrimeJet.WeakJump.over_field
#check PrimeJet.SharedPrime.W_adjacent
#check PrimeJet.SharedPrime.ordinary_pair
#check PrimeJet.SharedPrime.ordinary_pair_over_lower
#check PrimeJet.SharedPrime.paired_independent
#check PrimeJet.SharedPrime.paired_and_alternating
#check LucasRelations.seeds_and_towers
#check LucasRelations.ordinary_spaces_independent
#check LucasRelations.mixed_independent
#check LucasRelations.twoMixedDixon_independent
#check LucasRelations.four_minimal_recurrences
#check HalfBlocks.signed_first_digit
#check HalfBlocks.Both.mul
#check HalfBlocks.Directions.mul
#check HalfBlocks.independent_of_det
#check Companions.alternating_all_half
#check HalfBlocks.alternating_both
#check HalfBlocks.alternating_pair
#check LucasRelations.all_seeds_alternating_pair
#check LucasRelations.threeAlternating_independent
#check HalfBlocks.slope
#check HalfBlocks.cross_supported
#check HalfBlocks.cross_jump
#check HalfBlocks.higher_pair
#check HalfBlocks.alternating_tower
#check HalfBlocks.seeds_and_alternating_tower
#check HalfBlocks.alternating_spaces
#check HalfBlocks.three_minimal

/-! ## Theorem 12.1. Two jets per row for every individual label -/
#check LucasRelations.seed_log_transcendental
#check LucasRelations.seed_first_two
#check LucasRelations.seeds_with_derivatives_iff
#check LucasRelations.seeds_with_one_derivative
#check PrimeJet.SharedPrime.ordinary_jet_pair
#check HalfBlocks.alternating_jets
#check HalfBlocks.skew_jump
#check HalfBlocks.skew_supported
#check HalfBlocks.alternating_jet_pair
#check CompanionJets.distinct_stage_pairs
#check CompanionJets.same_scale_pairs
#check CompanionJets.singleton_lengths_ge_two
#check CompanionJets.singleton_enumerated_bounds
#check CompanionJets.singleton_trdeg_lower
#check CompanionJets.singleton_initial_pairs
#check CompanionJets.positive_pairs_over_seeds
#check CompanionJets.positive_pairs_and_all_seeds
#check CompanionJets.minimal_recurrence_pairs
#check CompanionJets.minimal_recurrence_pairs_and_other_seeds

/-! ## The ordinary quartic and its joint derivative fields -/
#check QuarticJet.least_rational
#check QuarticJet.least_complex
#check QuarticJet.secondary_least_rational
#check QuarticJet.secondary_least_complex
#check QuarticJet.least_rational_output
#check QuarticJet.lengths
#check QuarticJet.enumerated_lengths
#check QuarticJet.trdeg
#check QuarticJet.transcendence_basis
#check QuarticJet.Pair.lengths
#check QuarticJet.Pair.trdeg
#check QuarticJet.Pair.transcendence_basis
#check QuarticJet.LogPair.seeds_and_three
#check QuarticJet.LogPair.with_cubic_companion
#check QuarticJet.generates_of_subset

/-! ## Theorem 12.1. Joint lengths for the two cubics and the ordinary quartic -/
#check QuarticJet.Relative.extend
#check QuarticJet.CubicLast.top
#check QuarticJet.SeedTriple.g_transcendental
#check QuarticJet.Triple.independent
#check QuarticJet.Triple.relative_lengths
#check QuarticJet.Triple.prescribed_basis
#check QuarticJet.Triple.trdeg_formula
#check QuarticJet.Triple.eleven_jet_basis

/-! ## Initial derivatives in the simultaneous family and mixed companion indices -/
#check QuarticJet.Triple.prefix_lengths
#check CompanionJets.even_alternating_top_positive
#check CompanionJets.even_alternating_top_ge_two
#check MixedPairs.alternating_tail
#check MixedPairs.ordinary_tail
#check MixedPairs.with_all_seeds
#check MixedPairs.with_eleven_jets
#check MixedPairs.last_indices
#check MixedPairs.last_with_seeds
#check MixedPairs.last_with_eleven_jets

/-! ## Theorem A.3. Local presentation and recurrence -/
#check Cofactor.exists_chainMap
#check Cofactor.local_presentation_of_chainMap
#check Cofactor.truncated_minor_estimate
#check Cofactor.signed_minor_bound
#check Cofactor.exponent_formula
#check Cofactor.row_relation
#check Cofactor.centered_minor_ne_zero
#check Cofactor.ordinary_endpoints
#check Cofactor.alternating_endpoints
#check Cofactor.DegreeWitness
#check Cofactor.degree_witness
#check Cofactor.ordinary_degree_witness
#check Cofactor.alternating_degree_witness

/-! ## Theorem A.3. Primitive degree bounds -/
#check Cofactor.multiple_of_primitive
#check Cofactor.ordinary_primitive_exists
#check Cofactor.alternating_primitive_exists
#check Cofactor.ordinary_primitive_degree
#check Cofactor.alternating_primitive_degree
#check Cofactor.bostan_even
#check Cofactor.bostan_odd
#check Cofactor.alternating_even_bound
#check Cofactor.alternating_odd_bound

/-! ## Proposition A.4. Shift of the vertical contours -/
#check NegativeKernel.remove
#check NegativeKernel.decay
#check NegativeKernel.integrable_of_decay
#check NegativeKernel.shift_strip
#check NegativeKernel.shift
#check NegativeKernel.rising_center
#check NegativeKernel.difference_zero
#check NegativeKernel.combination

/-! ## Proposition A.4. Mixed moment determinant -/
#check MixedMoments.hyperbolic_moment_det_ne_zero
#check MixedMoments.appendix_moment_det_ne_zero
#check MixedMoments.centered_independent

/-! ## Proposition A.4. Vanishing at every negative row -/
#check RationalCertificate.Negative.local_numerator
#check RationalCertificate.Negative.LocalNumerator.initial
#check RationalCertificate.Negative.LocalNumerator.leading
#check RationalCertificate.Negative.vanish_at_row
#check RationalCertificate.Negative.expectedPower
#check RationalCertificate.Negative.NegativeRowBounds
#check RationalCertificate.Negative.bounds_of_separation
#check RationalCertificate.Negative.ordinary_bounds
#check RationalCertificate.Negative.alternating_bounds

/-! ## Theorems A.3 and A.4 for the same primitive recurrence -/
#check RationalCertificate.PrimitiveBounds
#check RationalCertificate.ordinary_primitive_bounds
#check RationalCertificate.alternating_primitive_bounds
#check RationalCertificate.ordinary_certificate_exists
#check RationalCertificate.alternating_certificate_exists


/-! ## Unrestricted coincident indices: linear relations and arbitrary representatives -/
#check Coincident.polynomial_relation_zero
#check Coincident.all_with_one
#check Coincident.all_representatives
#check Coincident.all_finite_prefixes
#check Coincident.all_bases_with_one
#check Coincident.all_bases
#check Coincident.all_minimal_recurrences
#check Coincident.ordinary_contraction
#check Coincident.ordinary_digit
#check Coincident.alternating_digit
#check Coincident.ordinary_high_digit_tracks
#check Coincident.alternating_high_digit_tracks


/-! ## Higher seed derivatives: relative transcendence basis and field generation -/
#check LucasRelations.all_seeds_over_all_projective_jets
#check LucasRelations.selectedSeedValues_independent
#check LucasRelations.projective_adjoin_seeds
#check LucasRelations.seedScalingRationalEquiv
#check LucasRelations.seedScalings_basis
#check LucasRelations.seedScalingField_trdeg
#check LucasRelations.seedDifferentialField_trdeg
#check LucasRelations.projective_eq_logarithmic_differentialField
#check LucasRelations.seed_forcing_eq_zero
#check LucasRelations.boundedProjectiveJets_generate
#check LucasRelations.projectiveSeedField_trdeg_le
#check LucasRelations.all_selected_seed_jets_independent
#check LucasRelations.selected_seed_jets_over_disjoint_derivatives


/-! ## Proposition 11.3: the ordinary cubic on its actual compactification -/
#check Franel.DixonPullback.ordinary_cubic_eq_pulled_dixon
#check Franel.DixonPullback.ordinary_projective
#check Franel.DixonPullback.Period.linearResidue_horizontal
#check Franel.DixonPullback.Period.linearResidue_factors
#check Franel.DixonPullback.Period.normalized_period
#check Franel.DixonPullback.ordinary_three_projective_minimal
#check Franel.DixonPullback.Torus.ordinary_cubic_compactification
#check Franel.DixonPullback.Torus.ordinary_cubic_middle
#check Franel.DixonPullback.Torus.ordinary_cubic_integer_bound


/-! ## Proposition 11.3: the signed cubic over the original parameter field -/
#check DixonElliptic.SignedTorus.signed_deRhamIso
#check DixonElliptic.SignedTorus.signed_hyperIso
#check DixonElliptic.SignedTorus.signed_residue_class_over_K
#check DixonElliptic.SignedTorus.constantProjection_derivative
#check DixonElliptic.SignedTorus.signedCoefficientPeriod_horizontal
#check DixonElliptic.SignedTorus.signedCoefficientPeriod_factors
#check DixonElliptic.SignedTorus.signedCoefficientPeriod_inverseY
#check DixonElliptic.SignedTorus.least_in_signed_H1
#check DixonElliptic.SignedTorus.least_signed_integer_bound
#check DixonElliptic.SignedTorus.alternating_three_signed_projective_minimal


/-! ## Exact fifth-power differential orders -/
#check FifthSeedOrder.least_rational
#check FifthSeedOrder.least_complex
#check FifthSeedOrder.top_companion_least_rational
#check FifthSeedOrder.top_companion_least_complex

/-! ## Arithmetic differential-order bounds for every exponent -/
#check SeedArithmeticLower.ordinary_companion_order
#check SeedArithmeticLower.alternating_companion_order
#check SeedArithmeticLower.companion_order
#check SeedArithmeticLower.seed_order_at_index
#check SeedArithmeticLower.seed_order
#check SeedArithmeticLower.seed_complex_order

/-! ## Further higher-seed field statements -/
#check LucasRelations.projectiveSeedJet_mem_initial
#check LucasRelations.selected_seed_jets_over_all_projective
#check LucasRelations.selected_seed_jets_independent
#check LucasRelations.unselected_seeds_over_seed_differentialField

/-! ## Arbitrary selected derivatives of every companion -/
#check Coincident.Derivatives.derivative_tracks
#check Coincident.Derivatives.polynomial_relation_zero
#check Coincident.Derivatives.all_with_one
#check Coincident.Derivatives.all_selected_derivatives


/-! ## Fifth-power recurrence and complete differential-order classification -/
#check FifthExplicit.recurrence
#check FifthCompanionOrder.first_least_rational
#check FifthCompanionOrder.first_least_complex
#check FifthCompanionOrder.canonical_orders
#check FifthCompanionOrder.canonical_complex_orders
#check FifthCompanionOrder.representative_least_rational
#check FifthCompanionOrder.representative_least_complex

/-! ## Three coincident ordinary first companions and a larger mixed family -/
#check CoincidentConvexity.second_difference_pos
#check CoincidentConvexity.secant_det_pos
#check FullPrimeBlocks.independent_of_det
#check Coincident.OrdinaryBlocks.cancelling_pair
#check Coincident.OrdinaryBlocks.ordinary_triple
#check Coincident.OrdinaryBlocks.ordinary_three_four_five
#check Coincident.MixedTriple.initial_independent
#check Coincident.MixedTriple.with_all_seeds

/-! ## Actual local fifth-power equations and conifold solutions -/
#check FifthLocal.fifth_seed_euler_equation
#check FifthLocal.fifth_seed_ordinary_equation
#check FifthLocal.local_operator_normalization
#check FifthLocal.constructed_solutions
#check FifthLocal.ConifoldField.solution_ordinary_equation
#check FifthLocal.ConifoldField.realization_ordinary_equation
#check FifthLocal.ConifoldField.fieldSpace_finrank
#check FifthLocal.ConifoldField.fieldVariation_range
#check FifthLocal.ConifoldField.fieldVariation_rank
#check FifthLocal.ConifoldField.turn_original_differential

/-! ## Actual local blocks in the minimal quartic and fifth-power modules -/
#check QuarticJet.Frobenius.monodromy_differential
#check QuarticJet.Frobenius.quartic_minimal_with_long_block
#check QuarticJet.Frobenius.ramified_top_ne_zero
#check FifthFrobenius.solution_equation
#check FifthFrobenius.fifth_minimal_with_long_block
#check FifthFrobenius.ramified_top_ne_zero
#check PeriodSubquotient.Connection.HasLongBlock.map

/-! ## Concrete fifth-power indicial identities -/
#check FifthLocal.Indicial.regular_zero
#check FifthLocal.Indicial.at_zero
#check FifthLocal.Indicial.regular_conifold
#check FifthLocal.Indicial.at_rational_conifold
#check FifthLocal.Indicial.at_quadratic_conifold
#check FifthLocal.Indicial.quadratic_conifold_leading_ne_zero
#check FifthLocal.Indicial.regular_double_zero
#check FifthLocal.Indicial.at_double_zero
#check FifthLocal.Indicial.at_infinity
#check FifthLocal.Indicial.infinity_symbol

/-! ## Degree-sensitive simple constituents of the logarithmic comparison -/
#check PeriodSubquotient.Connection.Simple.exclusion_serreClosed
#check DivisorialLog.log_property_in_degree
#check DivisorialLog.simple_log_constituent
#check DivisorialLog.simple_log_constituent_nonnegative
#check DivisorialLog.simple_in_ambient_of_boundary_exclusion

/-! ## Local constant fields and the finite Fuchs obstruction -/
#check FormalLog.Constants.no_new_constants
#check FormalLog.Constants.inverse_parameter_has_no_primitive
#check FormalLog.Constants.laurent_constant
#check FormalLog.Constants.logarithm_constants
#check FifthLocal.Indicial.leading_zero_iff
#check FifthLocal.Indicial.origin_leading
#check FifthLocal.FuchsObstruction.all_choices
#check FifthLocal.FuchsObstruction.no_fuchs_balance
#check PeriodSubquotient.Connection.FullSolutions.simple_of_top_variation

/-! ## Full fifth-power solution system and simplicity over the rational parameter field -/
#check FrobeniusVariations.nilpotent_chain_independent
#check FrobeniusVariations.solution_ext
#check FifthFrobenius.Fundamental.specialized_determinant
#check FifthFrobenius.Fundamental.determinant_ne_zero
#check FifthFrobenius.Fundamental.ordinary_determinant_ne_zero
#check FifthFrobenius.Full.module_finrank
#check FifthFrobenius.Full.full_solutions
#check FifthFrobenius.Full.constant_expansion
#check FifthFrobenius.Full.common_top
#check FifthFrobenius.SeedFunctional.seedFunctional_injective
#check FifthFrobenius.top_functional_injective
#check FifthFrobenius.fifth_simple
#check FifthFrobenius.fifth_simple_full_block

/-! ## Conifold action on the original rational differential module -/
#check FifthLocal.ConifoldModule.baseMap_derivative
#check FifthLocal.ConifoldModule.conifold_long_block
#check FifthLocal.ConifoldModule.functionals_finrank
#check FifthLocal.ConifoldModule.moduleVariation_mem
#check FifthLocal.ConifoldModule.moduleVariation_square_zero
#check FifthLocal.ConifoldModule.moduleVariation_rank
#check PeriodSubquotient.Connection.independent_over_solution_field
#check FifthLocal.ConifoldModule.full_solutions
#check FifthLocal.ConifoldModule.unique_solution_coordinates
#check FifthLocal.ConifoldModule.every_variation_on_one_line
#check FifthLocal.ConifoldModule.every_second_variation_zero

/-! ## Full harmonic prime digits and parabolic polynomial relations -/
#check Coincident.harmonicCorrection_lucas
#check Coincident.HarmonicDigits.harmonic_pair_independent
#check Coincident.HarmonicDigits.B5_two
#check Coincident.HarmonicDigits.B6_two
#check Coincident.HarmonicDigits.separated_three
#check FullPrimeBlocks.relation_flow
#check ParabolicPolynomial.eval_ne_zero
#check FullPrimeBlocks.parabolic_independent
#check FullPrimeBlocks.seed_field_algebraic
#check FullPrimeBlocks.independent_over_seed_field

/-! ## Four ordinary and five mixed coincident first companions -/
#check Coincident.HarmonicDigits.parabolic_coordinates_independent
#check Coincident.HarmonicDigits.ordinary_three_four_five_six
#check Coincident.MixedFour.initial_independent
#check Coincident.MixedFour.with_all_seeds

/-! ## Infinite selected families at a coincident first index -/
#check Coincident.HarmonicRank.peak_mul_lt
#check Coincident.HarmonicRank.quotient_limit
#check Coincident.HarmonicRank.affine_limit
#check linearIndependent_of_exponential_limits
#check Coincident.HarmonicRank.exists_independent_affine
#check Coincident.HarmonicDigits.digit_independent_of_linearIndependent
#check Coincident.HarmonicDigits.full_first_family_of_linearIndependent
#check Coincident.SelectedInfinite.exponents_strictMono
#check Coincident.SelectedInfinite.invariant_independent
#check Coincident.SelectedInfinite.ordinary_over_all_seed_derivatives
#check Coincident.SelectedInfinite.arbitrarily_many_coincident_first
#check Coincident.SelectedInfinite.all_seeds_independent
#check Coincident.SelectedInfinite.with_all_seeds_and_mixed_tails

/-! ## The actual complex fifth-power derivative module -/
#check FifthComplex.initial_jets_independent
#check FifthComplex.seedMap_injective
#check FifthComplex.topFunctional_injective
#check FifthComplex.simple
#check FifthComplex.full_solutions
#check FifthComplex.seedEquiv
#check FifthComplex.derivativeSpan_rank
#check FifthComplex.derivativeSpan_stable
#check FifthComplex.derivativeSpan_simple
#check FourthConcomitant.pairing_alternating
#check FourthConcomitant.pairing_nondegenerate
#check FourthConcomitant.derivative_eq_zero

/-! ## Literal torus hypersurfaces over the original parameter field -/
#check GenericHypersurface.existsUnique_lift
#check GenericHypersurface.presentation
#check GenericHypersurface.coordinateRing_domain
#check TorusHypersurface.ordinary_point
#check TorusHypersurface.alternating_point

/-! ## Partial prime operations at every positive denominator weight -/
#check WeightedPrimeBlocks.First.mul
#check WeightedPrimeBlocks.First.raise
#check PartialPrimeFlow.Operation.relation_flow
#check PartialPrimeFlow.Operation.linear_independent

/-! ## Unbounded multiplicity at every prescribed positive index -/
#check Coincident.HigherIndex.coordinates_independent
#check Coincident.HigherIndex.companions_of_linearIndependent
#check Coincident.EveryIndex.exponents_strictMono
#check Coincident.EveryIndex.in_recurrence_range
#check Coincident.EveryIndex.ordinary_over_all_seed_derivatives
#check Coincident.EveryIndex.arbitrarily_many_at_every_positive_index
#check Coincident.EveryIndex.all_seeds_independent
#check Coincident.EveryIndex.with_all_seeds_and_mixed_tails

/-! ## A horizontal alternating form for the actual fifth-power equation -/
#check FifthSymplectic.rationalPairing_alternating
#check FifthSymplectic.rationalPairing_nondegenerate
#check FifthSymplectic.extendedPairing_nondegenerate
#check FifthSymplectic.horizontal

/-! ## Actual fifth-power solution pairings over the complex constants -/
#check FifthSymplectic.Solutions.pair_constant
#check FifthSymplectic.Solutions.automorphism_preserves
#check FifthSymplectic.Solutions.originSolution_equation
#check FifthSymplectic.Solutions.complexGram_alternating
#check FifthSymplectic.Solutions.complexGram_nondegenerate

/-! ## Dimension and the actual polar divisor -/
#check GenericHypersurface.coordinateRing_trdeg_add_one
#check TorusHypersurface.ordinary_trdeg
#check TorusHypersurface.alternating_trdeg
#check TorusHypersurface.equation_ne_zero
#check TorusHypersurface.equation_regular
#check DivisorialLog.SmoothBoundary.residue_horizontal
#check DivisorialLog.SmoothBoundary.simple_constituent

/-! ## Infinite rank of the actual signed harmonic corrections -/
#check Coincident.OddHarmonicRank.leading_neg
#check Coincident.OddHarmonicRank.odd_raw
#check Coincident.OddHarmonicRank.halfReduced_eq
#check Coincident.OddHarmonicRank.quotient_limit
#check Coincident.OddHarmonicRank.exists_independent_affine
#check Coincident.SignedHarmonicDigits.half_normalized_law
#check Coincident.SignedHarmonicDigits.half_reduced_law
#check Coincident.SignedHarmonicDigits.half_affine_law
#check Coincident.OddDigitLaw.independent_of_linearIndependent
#check WeightedHalfPrimeBlocks.First.mul
#check WeightedHalfPrimeBlocks.First.raise

/-! ## Joint independence for ordinary and odd prime digits -/
#check Coincident.MixedDigits.paired_independent
#check Coincident.MixedDigits.independent_of_linearIndependent
#check Coincident.MixedDigits.basis_independent

/-! ## Actual alternating companions with unbounded coincident multiplicity -/
#check Coincident.AlternatingEveryIndex.exponents_strictMono
#check Coincident.AlternatingEveryIndex.in_recurrence_range
#check Coincident.AlternatingEveryIndex.alternating_over_all_seed_derivatives
#check Coincident.AlternatingEveryIndex.arbitrarily_many_at_every_positive_index
#check Coincident.AlternatingEveryIndex.all_seeds_independent

/-! ## Literal seed periods on both actual polar complements -/
#check TorusSeedPeriod.ordinary_hasSum
#check TorusSeedPeriod.ordinary_kernel
#check TorusSeedPeriod.ordinary_laurent_quotient
#check TorusSeedPeriod.ordinary_equation_coordinates
#check TorusSeedPeriod.ordinaryOpenCoordinates
#check TorusSeedPeriod.ordinaryOpenCoordinates_parameter
#check TorusSeedPeriod.alternating_hasSum
#check TorusSeedPeriod.alternating_kernel
#check TorusSeedPeriod.alternating_laurent_quotient
#check TorusSeedPeriod.alternating_equation_coordinates
#check TorusSeedPeriod.alternatingOpenCoordinates
#check TorusSeedPeriod.alternatingOpenCoordinates_parameter
#check Coincident.MixedHarmonicFamily.independent_over_all_seed_derivatives
#check Coincident.MixedHarmonicFamily.finite_independent

/-! ## Cross-family constants and invariant coefficient fields -/
#check Coincident.CrossConstants.half_affine_full_constant
#check Coincident.CrossConstants.ordinary_half_constant
#check Coincident.CrossConstants.ordinary_supported_half
#check SeedInvariantScalars.independent_of_joint
#check SeedInvariantScalars.silent
#check PartialPrimeFlow.Operation.unit_parabolic_independent

/-! ## Simultaneous infinite coincidence at every positive index -/
#check AlgebraicSelection.exists_transcendental_field_finite
#check AlgebraicSelection.exists_repeated_selection
#check Coincident.AllIndices.exponents_strictMono
#check Coincident.AllIndices.exponents_admissible
#check Coincident.AllIndices.all_companions_over_all_seed_derivatives
#check Coincident.AllIndices.arbitrary_finite_pattern
#check Coincident.AllIndices.all_seeds_independent
#check Coincident.MixedEveryIndex.exists_joint_infinite
#check Coincident.MixedEveryIndex.arbitrarily_many_in_both_families
#check Coincident.MixedEveryIndex.exists_joint_with_all_seeds
#check Coincident.HarmonicRank.raw_mean_le_binomial
#check TorusSeedCohomology.ordinary_reduction
#check TorusSeedCohomology.alternating_reduction
#check TorusSeedCohomology.ordinary_simple_constituent
#check TorusSeedCohomology.alternating_simple_constituent

/-! ## Boundary estimates and the scalar torus contribution -/
#check Coincident.HarmonicRank.raw_one_recurrence
#check Coincident.HarmonicRank.raw_one_ratio
#check Coincident.HarmonicRank.raw_mean_lt_log_two
#check Coincident.HarmonicRank.seed_boundary_bound
#check Coincident.HarmonicRank.seed_boundary_summable
#check Coincident.HarmonicRank.seed_boundary_lower
#check Coincident.HarmonicRank.weighted_seed_boundary_not_summable
#check Coincident.HarmonicRank.harmonic_boundary_summable
#check Coincident.HarmonicRank.seed_boundary_sum_ge_one
#check Coincident.HarmonicRank.harmonic_boundary_ratio_lt_log_two
#check UnitCharacterDerivation.integer_eigen
#check TorusBlockCohomology.topToFace_surjective
#check TorusBlockCohomology.topToFace_horizontal
#check TorusBlockCohomology.intrinsic_top_mem
#check TorusLaurentDensities.evaluate_surjective
#check TorusLaurentDensities.character_exact
#check TorusLaurentDensities.scalarClass_surjective
#check TorusLaurentDensities.scalarClass_horizontal
#check TorusLaurentDensities.scalar_top_mem
#check DivisorialLog.RingComplex.affineIsoHyper_horizontal
#check DivisorialLog.RingComplex.affineIso_property

/-! ## Every prescribed ordinary exponent at a fixed positive index -/
#check Coincident.HarmonicRank.raw_mean_limit_varying
#check Coincident.HarmonicRank.raw_mean_limit
#check Coincident.HarmonicRank.no_analytic_boundary_factor
#check Coincident.OrdinaryPrescribedComplete.affine_independent
#check Coincident.OrdinaryPrescribedComplete.all_first_companions
#check Coincident.OrdinaryPrescribedComplete.all_at_fixed_index
#check Coincident.OrdinaryPrescribedComplete.prescribed_companions
#check Coincident.OrdinaryPrescribedComplete.prescribed_companions_and_all_seeds
#check Coincident.OrdinaryPrescribedComplete.eventually_transcendental_over_finite
#check Coincident.OrdinaryPrescribedComplete.eventually_independent_extension
#check Coincident.MixedPrescribed.admissible_prescribed_ordinary_selected_alternating_with_seeds
#check Coincident.OrdinaryPrescribedTower.with_all_seeds

example (j : ℕ) (hj : 0 < j) :
    AlgebraicIndependent (PrimeJet.field PrimeJet.seeds)
      (fun n : ℕ ↦ CompanionJets.series (Companions.ordinaryCompanion (n+2*j+1) j)) :=
  Coincident.OrdinaryPrescribedComplete.all_at_fixed_index j hj

/-! ## Cofinite extension by actual alternating companions -/
open Filter
#check AlgebraicSelection.finite_algebraic_members_of_infinite_subsets
#check Coincident.SignedPrescribed.exists_independent_on_infinite
#check Coincident.SignedPrescribed.independent_companions_in_infinite_set
#check Coincident.SignedPrescribed.eventually_actual_alternating_transcendental
#check Coincident.SignedPrescribed.eventually_actual_alternating_extension

example {ι : Type*} [Finite ι] (j : ℕ) (hj : 0 < j)
    (g : ι → LaurentSeries ℂ)
    (hg : AlgebraicIndependent (PrimeJet.field PrimeJet.seeds) g) :
    ∀ᶠ r in Filter.atTop, AlgebraicIndependent (PrimeJet.field PrimeJet.seeds)
      (fun o : Option ι ↦ o.elim
        (CompanionJets.series (Companions.alternatingCompanion r j)) g) :=
  Coincident.SignedPrescribed.eventually_actual_alternating_extension j hj g hg

/-! ## Higher Lucas quotients and derivative-pair independence -/
#check LucasRelations.proper_fraction_degree_bound
#check LucasRelations.bounded_fraction_lift
#check LucasRelations.Digits.derivative_quotient_rational
#check LucasRelations.seed_jet_quotient_rational
#check LucasRelations.seed_jet_pair_iff_linearIndependent
#check LucasRelations.seed_jet_pair_below_order
#check LucasRelations.seed_jet_pair_below_arithmetic_bound
#check FormalLog.no_common_taylor_derivative_ratio
#check FifthComplex.complexJet_eq_seedJet
#check FifthComplex.no_rational_two_derivative_relation
#check FifthComplex.distinct_derivative_quotient_transcendental
#check FifthComplex.distinct_derivative_pairs_independent
#check FifthComplex.shifted_derivatives_independent
#check FifthComplex.shifted_derivatives_span
#check FifthComplex.four_consecutive_generate

open scoped RatFunc

example (k l : ℕ) (hkl : k ≠ l) :
    AlgebraicIndependent (RatFunc ℂ) ![FifthComplex.complexJet k,FifthComplex.complexJet l] :=
  FifthComplex.distinct_derivative_pairs_independent hkl

/-! ## Prescribed signed triples and complete mixed solution spaces -/
#check Coincident.SignedPrescribed.coordinate_determinant_pos
#check Coincident.SignedPrescribed.reduced_differences_independent
#check Coincident.SignedPrescribed.reduced_triple_independent
#check Coincident.SignedPrescribed.relative_companions_from_differences
#check Coincident.SignedPrescribed.actual_triple_companions
#check Coincident.SignedPrescribed.actual_triple_with_seeds
#check Coincident.MixedOddInvariants.all_ordinary_over_invariants
#check Coincident.OddInvariantTower.odd_supported_moving
#check Coincident.OddInvariantTower.ordinary_tower_joint_invariants
#check Coincident.PrescribedMixed.independent
#check Coincident.PrescribedMixed.with_all_seeds
#check Coincident.MixedSpaces.labels_independent
#check Coincident.MixedSpaces.space_of_eight
#check Coincident.MixedSpaces.minimal_recurrences
#check Coincident.MixedSpaces.three_through_six
#check Coincident.MixedSpaces.three_through_six_card
#check Coincident.LastCompanions.lastIndex_is_last
#check Coincident.LastCompanions.independent
#check Coincident.LastCompanions.with_all_seeds

example : AlgebraicIndependent (PrimeJet.field PrimeJet.seeds)
    ![CompanionJets.series (Companions.alternatingCompanion 8 3),
      CompanionJets.series (Companions.alternatingCompanion 19 3),
      CompanionJets.series (Companions.alternatingCompanion 104 3)] :=
  Coincident.SignedPrescribed.actual_triple_companions
    (by decide) (by decide) (by decide) (by decide) (by decide)

example (s t u v : ℕ) (hst : s < t) (huv : u < v) :
    LucasRelations.SpaceIndependent (Coincident.MixedSpaces.labels s t u v) :=
  Coincident.MixedSpaces.labels_independent hst huv

example : Fintype.card
    (Σ k : Fin 8, Fin (Coincident.MixedSpaces.labels 0 1 0 1 k).width) = 18 :=
  Coincident.MixedSpaces.three_through_six_card

/-! ## Derivative pairs jointly with every remaining seed label -/
#check LucasRelations.seed_field_family_with_remaining_jets
#check LucasRelations.seed_pair_with_remaining_jets
#check LucasRelations.seed_pair_below_arithmetic_bound_with_remaining
#check FifthComplex.distinct_derivative_pair_with_all_other_jets
#check FifthComplex.relative_family_with_distinct_derivative_pair
#check Coincident.LastCompanions.with_fifth_pair_and_all_other_jets

/-! ## The actual fifth-power solution field and its automorphisms -/
#check PeriodSubquotient.Connection.solutionField_eq_basis
#check PeriodSubquotient.Connection.solutionField_derivative
#check PeriodSubquotient.Connection.solutionField_eq_of_full_bases
#check DifferentialConstants.independent_over_differential_field
#check FifthSolutionField.generated_by_fundamental_matrix
#check FifthSolutionField.finitely_generated
#check FifthSolutionField.derivative_mem
#check FifthSolutionField.base_constants
#check FifthSolutionField.constants
#check FifthSolutionField.fundamentalMatrix_determinant_ne_zero
#check FifthSolutionField.full_solutions
#check FifthSolutionField.independent_of_basis
#check FifthSolutionField.minimal
#check FifthSolutionField.representation_injective
#check FifthSolutionField.actionMatrix_symplectic
#check FifthSolutionField.actionMatrix_originTurn
#check FifthSolutionField.origin_variation_nilpotency
#check FifthSolutionField.fundamentalMatrix_equation
#check FifthSolutionField.differential_embedding_range
#check FifthSolutionField.differential_embedding_eq_automorphism
#check FifthSolutionField.independent_constants_in_extension

/-! ## Uniform prescribed signed families and arbitrary quadruples -/
#check DiscreteChebyshev.eventually_positive
#check DiscreteChebyshev.positive_of_initial_consecutive
#check Coincident.SignedPrescribed.uniform_differences
#check Coincident.SignedPrescribed.uniform_companions_with_reference
#check Coincident.SignedPrescribed.uniform_actual_companions
#check Coincident.SignedPrescribed.uniform_actual_with_seeds
#check Coincident.SignedPrescribed.quartic_consecutive_positive
#check Coincident.SignedPrescribed.reduced_three_differences_independent
#check Coincident.SignedPrescribed.actual_quadruple_companions
#check Coincident.SignedPrescribed.actual_quadruple_with_seeds
#check Coincident.SignedPrescribed.quadruple_with_ordinary_tower
#check Coincident.SignedPrescribed.uniform_with_ordinary_tower

example : AlgebraicIndependent (PrimeJet.field PrimeJet.seeds)
    ![CompanionJets.series (Companions.alternatingCompanion 8 3),
      CompanionJets.series (Companions.alternatingCompanion 19 3),
      CompanionJets.series (Companions.alternatingCompanion 104 3),
      CompanionJets.series (Companions.alternatingCompanion 1001 3)] :=
  Coincident.SignedPrescribed.actual_quadruple_companions
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

example (n j : ℕ) (hj : 0 < j) :
    ∃ N : ℕ, ∀ r : Fin n → ℕ, Function.Injective r → (∀ i, N ≤ r i) →
      AlgebraicIndependent (PrimeJet.field PrimeJet.seeds)
        (fun i ↦ CompanionJets.series (Companions.alternatingCompanion (r i) j)) :=
  Coincident.SignedPrescribed.uniform_actual_companions n j hj

/-! ## Differential descent and comparison of the actual fifth-power fields -/
#check DifferentialConstants.eq_span_horizontal
#check DifferentialConstants.polynomial_ideal_descent
#check DifferentialConstants.exists_constant_specialization
#check DifferentialMatrix.exists_differential_comparison
#check DifferentialMatrix.exists_surjective_ring_comparison
#check DifferentialMatrix.exists_solutionRing_equiv
#check NoetherianRing.injective_of_surjective
#check NoetherianRing.injective_of_mutual_surjections
#check DifferentialFraction.equivalence_differential
#check FifthSolutionRingComparison.origin_conifold_differential_equivalence
#check FifthSolutionRingComparison.origin_conifold_fraction_equivalence
#check FifthSolutionRingComparison.originFractionMap_surjective
#check FifthSolutionRingComparison.conifold_to_origin_differential_equivalence

/-! ## Actual origin translations and the explicit remaining group premise -/
#check FifthSolutionField.originTranslationHom
#check FifthSolutionField.originTranslationHom_injective
#check PolynomialOrbit.independent_of_constant_orbit
#check SymplecticVectorOrbit.exists_isometry_sending
#check FifthSolutionField.fullColumnOrbit_of_fullSymplecticImage
#check FifthSolutionField.four_seed_jets_of_fullOrbit
#check FifthSolutionField.four_seed_jets_of_fullSymplecticImage

/-! ## The actual ordinary quartic minimal connection -/
#check QuarticFrobenius.module_finrank
#check QuarticFrobenius.full_solutions
#check QuarticFrobenius.quartic_simple
#check QuarticFrobenius.seed_constituent

/-! ## The actual conifold action in the common origin field -/
#check FifthConifoldTransport.conifoldTurn
#check FifthConifoldTransport.conifoldTurn_ne_one
#check FifthConifoldTransport.transportedFunctional_solution
#check FifthConifoldTransport.transported_basis_independent
#check FifthConifoldTransport.transported_basis_span
#check FifthConifoldTransport.transported_system_turn
#check FifthConifoldTransport.transported_variation_formula
#check FifthConifoldTransport.transported_variation_ne_zero
#check FifthConifoldTransport.transported_variation_rank
#check FifthConifoldTransport.transported_variation_square_zero

/-! ## Prescribed signed quintuples, mixed towers, and uniform extensions -/
#check Coincident.SignedPrescribed.actual_quintuple_companions
#check Coincident.SignedPrescribed.actual_quintuple_with_seeds
#check Coincident.SignedPrescribed.actual_quintuple_with_ordinary_tower
#check Coincident.SignedPrescribed.quintuple_coefficient_determinant
#check Coincident.SignedPrescribed.uniform_extension_of_quintuple
#check Coincident.SignedPrescribed.actual_quintuple_with_uniform_tail

example : AlgebraicIndependent (PrimeJet.field PrimeJet.seeds)
    (fun i : Fin 5 => CompanionJets.series
      (Companions.alternatingCompanion (![8,19,104,1001,10001] i) 3)) :=
  Coincident.SignedPrescribed.actual_quintuple_companions
    ![8,19,104,1001,10001] (by decide) (by decide) 3 (by decide) (by decide)

/-! ## Fixed fields and irreducibility of actual differential Galois actions -/
#check DifferentialMatrix.solutionRing_differential_simple
#check DifferentialConstants.exists_constant_specialization_ne_zero
#check TensorDescent.mem_base_of_nilpotent_tensor_difference
#check DifferentialMatrix.fixed_element_mem_base
#check FifthSolutionField.originFractionRing
#check FifthSolutionField.fixed_element_mem_base
#check FifthSolutionField.fixed_iff_mem_base
#check FifthSolutionField.origin_solutionRing_simple
#check FifthSolutionField.irreducible_of_fixed_field

/-! ## Complete fifth-power symplectic image and derivative transcendence bases -/
#check SymplecticTransvectionGeneration.isometry_mem
#check UnipotentCubicAxes.full_group_of_cyclic_axis
#check FifthConifoldTranslations.conifoldTranslationHom
#check FifthConifoldTranslations.conifoldTranslationHom_injective
#check FifthConifoldCoordinates.actionMatrix_eq
#check FifthConifoldCoordinates.full_transvection_subgroup
#check FifthSolutionField.representation_irreducible
#check FifthSolutionField.fullSymplecticImage
#check FifthSolutionField.symplecticRepresentation_bijective
#check FifthSolutionField.differentialGaloisEquiv
#check FifthSolutionField.fullColumnOrbit
#check FifthSolutionField.four_seed_jets
#check FifthComplex.derivativeField_closed
#check FifthComplex.initialJets_transcendenceBasis
#check FifthComplex.derivativeField_trdeg
#check FifthComplex.shiftedJets_transcendenceBasis
#check FifthComplex.four_consecutive_algebraicIndependent
#check FifthComplex.derivativeFieldRationalEquiv

/-! ## Complex quartic simplicity and positive-power origin obstructions -/
#check PeriodSubquotient.Connection.simple_of_full_variation_chain
#check QuarticComplex.simple
#check QuarticComplex.rank_three
#check QuarticComplex.seedMap_horizontal
#check QuarticComplex.derivativeSpan_simple
#check QuarticComplex.nonzero_generates_derivativeSpan
#check FifthSolutionField.origin_power_full_chain
#check FifthSolutionField.origin_no_finite_permutation
#check FifthSolutionField.no_finite_block_system

/-! ## Shifted fifth-power quartets with every other seed and last companions -/
#check FifthComplex.four_consecutive_with_all_other_jets
#check FifthComplex.relative_family_with_four_consecutive_derivatives
#check Coincident.LastCompanions.with_fifth_quartet_and_all_other_jets

/-! ## Explicit quartic orthogonal coordinates and elementary generation -/
#check QuarticSolutionField.origin_scalar_independent
#check QuarticSolutionField.actionMatrix_originTranslation
#check QuarticSolutionField.gram_normal_form
#check QuarticSolutionField.normalizedMatrix_originTranslation
#check QuarticSolutionField.normalizedMatrix_determinant
#check QuarticSolutionField.normalizedRepresentation_irreducible
#check SeedOrthogonalThreeContinuation.units_mem_of_upper_lower
#check SeedOrthogonalThreeContinuation.units_mem_of_upper_lower_and_negative

/-! ## Full actual ordinary quartic differential Galois group -/
#check OrthogonalThreeOppositeRoot.lower_mem_of_irreducible
#check QuarticSolutionField.fullOrthogonalImage
#check QuarticSolutionField.orthogonalRepresentation_bijective
#check QuarticSolutionField.differentialGaloisEquiv


/-! ## General nilpotent-residue formal systems and complete Bessel bases -/
#check FormalNilpotentGauge.existsUnique_gauge
#check FormalNilpotentFundamental.fundamental_equation
#check FormalNilpotentFundamental.translation_fundamental
#check FormalNilpotentFundamental.existsUnique_solution
#check NilpotentExponentialBlocks.exp_sub_one_pow_eq_zero_iff
#check SeedBesselBasisContinuation.solutionSpace_finrank
#check SeedBesselBasisContinuation.solutionSpace_eq_span
#check SeedBesselParameterContinuation.basisSeries_parameter_formula
#check SeedBesselProductContinuation.primitive_eq_constant
#check SeedBesselProductContinuation.restore_primitive

/-! ## Exact complete derivative fields of every quartic representative -/
#check QuarticRepresentativeDerivativeFields.adaptedTuple_independent
#check QuarticRepresentativeDerivativeFields.singleField_three_generated
#check QuarticRepresentativeDerivativeFields.nonseedField_trdeg
#check QuarticRepresentativeDerivativeFields.seedLineField_trdeg
#check QuarticRepresentativeDerivativeFields.seedLine_two_generated
#check QuarticRepresentativeDerivativeFields.seedLine_two_independent

/-! ## Full formal variation kernels and the Taylor criterion -/
#check FormalNilpotentFundamental.translation_differential
#check FormalNilpotentFundamental.iterate_variation_eq_zero_iff
#check FormalNilpotentFundamental.monodromy_bound_iff
#check FormalNilpotentFundamental.translation_fixed_iff_taylor
#check FormalNilpotentGauge.existsUnique_taylor_solution

/-! ## Actual products and both all-exponent restored ranks -/
#check SeedBesselCompanionContinuation.restore_ordinary_primitive
#check SeedBesselCompanionContinuation.restore_alternating_primitive
#check SeedBesselMomentContinuation.moments_eq_restored_products
#check SeedOrdinaryProductRankContinuation.ordinary_product_injective
#check SeedOrdinaryProductRankContinuation.restoredProductSpace_finrank
#check SeedOddPrimitiveArithmeticContinuation.oddSignedCompanion_linearIndependent
#check SeedAlternatingProductRankContinuation.alternating_product_image_injective
#check SeedAlternatingProductRankContinuation.restoredAlternatingProductSpace_finrank

/-! ## Finite quartic families and arbitrary interleaved Dixon towers -/
#check QuarticRepresentativeDerivativeFields.family_trdeg_rank_formula
#check QuarticRepresentativeDerivativeFields.family_rational
#check QuarticRepresentativeDerivativeFields.relative_trdeg
#check QuarticRepresentativeDerivativeFields.pairRationalEquiv
#check QuarticRepresentativeDerivativeFields.successive_transcendenceBasis
#check QuarticRepresentativeDerivativeFields.mixed_family_rational
#check QuarticRepresentativeDerivativeFields.mixed_relative_trdeg
#check QuarticRepresentativeDerivativeFields.mixed_exact_increments
#check QuarticRepresentativeDerivativeFields.mixed_successive_transcendenceBasis
#check QuarticRepresentativeDerivativeFields.mixed_sum_lengths

/-! ## Actual joint homogeneous origin/conifold comparison -/
#check OrdinaryPoint.existsUnique_fundamental
#check DifferentialMatrix.isFractionRing_generated_system
#check QuarticFifthJoint.exists_supported_field_automorphism

/-! ## Exact Taylor parts of both actual restored product images -/
#check SeedRestoredTaylorContinuation.ordinary_taylor_iff
#check SeedRestoredTaylorContinuation.alternating_log_free_iff
#check SeedAlternatingTaylorContinuation.alternatingTaylorDescent_eq_span
#check SeedAlternatingTaylorContinuation.alternating_taylor_iff

/-! ## Actual extension into the joint quartic/fifth-power fraction field -/
#check QuarticFifthJoint.Origin.exists_fifth_automorphism_extension

/-! ## Arbitrary finite ordinary-cubic, quartic, and signed-cubic families -/
#check CubicRepresentativeDerivativeFields.family_trdeg
#check ThreeFamilyDerivativeFields.degree_eq_rank_formula
#check ThreeFamilyDerivativeFields.family_rational
#check ThreeFamilyDerivativeFields.relative_trdeg
#check ThreeFamilyDerivativeFields.exact_increments
#check ThreeFamilyDerivativeFields.successive_transcendenceBasis
#check ThreeFamilyDerivativeFields.sum_lengths

/-! ## Scalar extensions and the relative fifth action -/
#check SeedScalarTaylorContinuation.ordinary_taylor_iff
#check SeedScalarTaylorContinuation.alternating_taylor_iff
#check QuarticFifthRelative.exists_supported_fifth_extension
#check QuarticFifthRelative.full_relative_symplectic_image
#check FifthRelativeCriterion.full_relative_action
#check QuarticCompanionAffine.origin_equation
#check QuarticCompanionAffine.Conifold.equation
#check QuarticCompanionFifthJoint.origin_conifold_fraction_equivalence
#check QuarticCompanionFifthRelative.exists_supported_fifth_extension
#check QuarticCompanionFifthRelative.allDerivativeField_trdeg
#check QuarticCompanionFifthTransport.factorFractionMap_fieldRange
#check QuarticCompanionFifthOriginBridge.four_actual_fifth_jets_independent
#check Coincident.GeneralCompanionAnchor.Positive.finite_actual_block
#check Coincident.GeneralCompanionAnchor.Positive.finite_actual_block_and_all_seeds
#check MixedCompanionNineGerms.algebraicIndependent_iff
#check MixedCompanionNineGerms.membership_iff
#check MixedCompanionNineGerms.relative_degree
#check Coincident.GeneralCompanionAnchor.Positive.all_indices_and_variable_indices
#check Coincident.GeneralCompanionAnchor.Positive.all_indices_and_variable_indices_and_all_seeds
#check QuarticCompanionFifthOriginBridge.four_source_fifth_jets_independent
#check QuarticCompanionFifthOriginBridge.actualDerivativeField_trdeg
#check QuarticCompanionFifthOriginBridge.shiftedActualSeedJets_transcendenceBasis
#check FifthCompanionGalois.subgroup_eq_top_of_full_restriction
#check FifthAffineRelativeCriterion.full_relative_action
#check QuarticFifthAugmentedJoint.homogeneous_compatibility
#check QuarticFifthAugmentedRelative.every_fifth_supported
#check PolynomialOrbit.independent_of_affine_constant_box_orbit
#check FifthCompanionRelativeOrbit.twelve_independent
#check QuarticFifthAugmentedRelative.twelve_fifth_jets_over_quartic
#check QuarticFifthAugmentedRelative.fifthJetField_trdeg
#check Coincident.GeneralCompanionAnchor.Germs.algebraicIndependent_iff
#check Coincident.GeneralCompanionAnchor.Germs.relative_degree
#check FifthCompanionDerivativeSource.image_adjoin_eq
#check QuarticFifthAugmentedRelative.fifthDerivativeField_trdeg
#check QuarticFifthAugmentedRelative.shiftedFifthJets_transcendenceBasis
#check QuarticFifthAugmentedRelative.seventeen_laurent_jets_independent
#check QuarticFifthAugmentedRelative.mixedJetField_trdeg
#check QuarticFifthAugmentedRelative.mixedDerivativeField_trdeg
#check QuarticFifthAugmentedRelative.mixed_derivative_increments
#check CompanionJets.increments_of_independent_initials

/-! ## Sharp orders, canonical solutions and simplicity at every exponent -/
#check SeedSharp.ordinary_least
#check SeedSharp.alternating_least
#check SeedSharp.ordinary_least_complex
#check SeedSharp.alternating_least_complex
#check SeedSharp.ordinary_seedSolutionSpan
#check SeedSharp.alternating_seedSolutionSpan
#check SeedSharp.ordinary_representative
#check SeedSharp.alternating_representative
#check SeedSharp.restored_equation
#check SeedSharp.ordinary_reverse
#check SeedSharp.alternating_reverse
#check SeedIndicialBound.dimension_bound
#check SeedPropagation.ordinary_simple
#check SeedPropagation.alternating_simple
#check SeedPropagation.ordinary_quotient_simple
#check SeedPropagation.alternating_quotient_simple
#check SeedPropagation.Descent.complex_ordinary_series
#check SeedPropagation.Descent.complex_alternating_series
#check ComplexSeed.spanJets_eq_cyclic
#check ComplexSeed.vector_independent
#check ComplexSeed.ordinary_simple
#check ComplexSeed.alternating_simple
#check ComplexSeed.ordinary_irreducible
#check ComplexSeed.alternating_irreducible
#check SeedJetCommon.ordinary_kernel
#check SeedJetCommon.alternating_kernel
#check SeedJetCommon.ordinary_complex_taylor
#check SeedJetCommon.alternating_complex_taylor

/-! ## Indicial multiplicities, logarithmic blocks and the degree obstruction -/
#check SeedSharp.ordinary_indicial_exact
#check SeedSharp.alternating_indicial_exact
#check GeometricObstruction.ordinary_long_block
#check GeometricObstruction.alternating_long_block
#check GeometricObstruction.ordinary_residue_lower_bound
#check GeometricObstruction.alternating_residue_lower_bound
#check GeometricObstruction.quartic_least_residue_bound
#check GeometricObstruction.fifth_least_residue_bound
#check GeometricObstruction.seed_sharp_of_residue_bound
#check CentralBinomialGeometry.central_not_rational
#check CentralBinomialGeometry.central_minimal_nonscalar

/-! ## Simultaneous companion families and mixed derivative fields -/
#check Coincident.CompanionBlocks.two_blocks
#check Coincident.CompanionBlocks.Rotating.rotating_pairs
#check Coincident.CompanionBlocks.Rotating.Mixed.at_most_six
#check Coincident.CompanionBlocks.Rotating.Mixed.batches_with_pairs_and_all_seeds
#check Coincident.CompanionBlocks.Rotating.Germs.trdeg
#check Coincident.CompanionBlocks.Rotating.Germs.relative_degree
#check FifthDerivativeSeparation.field_of_sums
#check QuarticFifthSpans.shifted_over_quartic
#check QuarticFifthSpans.mixture_rational
#check QuarticFifthSpans.mixture_trdeg
#check QuarticFifthSpans.exact_increments
#check QuarticFifthSpans.successive_transcendenceBasis
