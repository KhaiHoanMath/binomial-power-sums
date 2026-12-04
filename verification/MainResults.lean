import BinomialPowerSums

/-! # Manuscript entry points

These commands print the public Lean statements. The separate audit checks
the axiom dependencies of every declaration in every project module.
-/

open BinomialPowerSums

/-! ## Theorem 1.1.1. Least orders and leading characteristic polynomials -/
#check ordinary_least_order
#check alternating_least_order
#check ordinary_characteristic_dvd
#check alternating_characteristic_dvd
#check ordinary_minimal_characteristic
#check alternating_minimal_characteristic
#check Characteristic.integral_trigonometric_characteristics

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

/-! ## Theorem 1.3.1. Exact grade and order of a rational differential operator -/
#check MinimalArithmetic.ordinary_grade_and_growth
#check MinimalArithmetic.alternating_grade_and_growth
#check AperySpace.ordinary_minimal_rational_differential_order
#check AperySpace.alternating_minimal_rational_differential_order
#check HarmonicPeriods.companion_rational_periods

#check HarmonicPeriods.ordinary_minimal_rational_periods
#check HarmonicPeriods.alternating_minimal_rational_periods
#check HarmonicPeriods.alternating_original_variable_period

/-! ## Appendix. An actual summation certificate for every minimal recurrence -/
#check RationalCertificate.ordinary_certificate
#check RationalCertificate.normalized_alternating_certificate
