import BinomialPowerSums

/-! # Manuscript entry points

The examples check the unrestricted exponent ranges. The commands print
the public statements. The separate audit checks
the axiom dependencies of every declaration in every project module.
-/

open BinomialPowerSums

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

/-! ### Finite étale geometric origin at exponent two -/
#check CentralBinomialGeometry.cover_smooth_proper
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
#check RelativeCone.affineTopConeEquiv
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

/-! ### Local residue computations and reduction to proper strata -/
#check TorusResidue.normalizedPeriod_logarithmicDensity
#check ProductLogResidue.residue_exact
#check ProductLogResidue.residue_horizontal
#check ProductLogResidue.homotopy_identity
#check PeriodSubquotient.spectralSequence_filtered_abutment
#check PeriodSubquotient.SerreClosed.corrected_period_sum

/-! ## Appendix A. An actual summation certificate for every minimal recurrence -/
#check RationalCertificate.ordinary_certificate
#check RationalCertificate.normalized_alternating_certificate
