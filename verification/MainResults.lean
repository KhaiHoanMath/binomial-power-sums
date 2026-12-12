import BinomialPowerSums

/-! # Manuscript entry points

The examples fix the exponent ranges, the target of the affine comparison,
and its behavior at a Laurent pole. The commands print the public statements.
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

/-! ## Theorem A.3. Cofactor estimates given the cyclic presentation, and the degree formulas -/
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
