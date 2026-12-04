import BinomialPowerSums

/-! # Manuscript entry points

These commands display the public theorem statements with their quantifiers.
The root library and the separate axiom audit check their proofs.
-/

open BinomialPowerSums

/-! ## Theorem 1.1.1. Orders and leading characteristic polynomials -/
#check ordinary_order_upper_bound
#check alternating_order_upper_bound
#check ordinary_least_order
#check ordinary_reverse_transfer
#check ordinary_no_order_one
#check ordinary_no_order_two
#check ordinary_five_least_order
#check ordinary_six_least_order
#check alternating_prime_least_order
#check alternating_two_pow_least_order
#check alternating_totient_order_bound
#check Characteristic.integral_trigonometric_characteristics
#check Moment.ordinary_dominant_characteristic_root
#check alternating_primitive_characteristic_root

/-! ## Theorem 1.1.2. Monic generators and irreducibility -/
#check PrincipalAnnihilator.ordinary
#check PrincipalAnnihilator.alternating
#check PrincipalAnnihilator.IsPrincipal.unique_on_solution

/-! ## Theorem 1.2.1. Rational solutions -/
#check CompanionSolutionSpaces.ordinary_common_basis
#check CompanionSolutionSpaces.alternating_common_basis
#check MinimalArithmetic.ordinary_bounded
#check MinimalArithmetic.alternating_bounded
#check MinimalArithmetic.ordinary_diagonal
#check MinimalArithmetic.alternating_diagonal
#check MinimalArithmetic.ordinary_lattice
#check MinimalArithmetic.alternating_lattice
#check latticeDenominator_eq_bernoulli_den
#check Companions.ordinary_apery_limit
#check AperySpace.ordinary_minimal_solution_iff
#check AperySpace.ordinary_minimal_ratio_limit
#check AperySpace.ordinary_degree_growth
#check Companions.ordinary_first_apery_limit
#check ordinary_commonDenominator_log_bounds
#check alternating_commonDenominator_log_estimate

/-! ## Theorem 1.3.1. G-functions and the exact denominator grade -/
#check MinimalArithmetic.ordinary_grade_and_growth
#check MinimalArithmetic.alternating_grade_and_growth
