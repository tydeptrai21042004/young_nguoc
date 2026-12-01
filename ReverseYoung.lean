import ReverseYoung.Geometry.PairAlgebra
import ReverseYoung.Geometry.ScalarEquality
import ReverseYoung.Geometry.SecondOrder
import ReverseYoung.Hartley.Asymptotic
import ReverseYoung.Hartley.NearEndpoint
import ReverseYoung.Hartley.NumericalCertificates

/-! Main entry point: all proof modules and the 36 tracked manuscript targets. -/

-- Lemma 2.1(i)
example : ReverseYoung.Statement.scalarCancellation := ReverseYoung.scalar_cancellation_candidate

-- Lemma 2.1(i), equality
example : ReverseYoung.Statement.scalarEquality := ReverseYoung.scalar_equality_candidate

-- Lemma 2.1(i), sharpness
example : ReverseYoung.Statement.scalarSharp := ReverseYoung.scalar_sharp_candidate

-- Lemma 2.1(ii)
example : ReverseYoung.Statement.scalarBalance := ReverseYoung.scalar_balance_candidate

-- Lemma 2.1(ii), second-order sharpness
example : ReverseYoung.Statement.balanceSecondOrder := ReverseYoung.balance_second_order_candidate

-- Proposition 2.2
example : ReverseYoung.Statement.energyCompatibility := ReverseYoung.energy_compatibility_candidate

-- Theorem 2.3
example : ReverseYoung.Statement.abstractRemainder := ReverseYoung.abstract_remainder_candidate

-- Theorem 2.3, coefficient positivity
example : ReverseYoung.Statement.positiveKappa := ReverseYoung.positive_kappa_candidate

-- Proposition 2.4
example : ReverseYoung.Statement.sharpThreshold := ReverseYoung.sharp_threshold_candidate

-- Equation ordinary-young
example : ReverseYoung.Statement.reverseYoung := ReverseYoung.reverse_young_candidate

-- Equation ordinary-young, mass
example : ReverseYoung.Statement.ordinaryMass := ReverseYoung.ordinary_mass_candidate

-- Corollary 3.1
example : ReverseYoung.Statement.transfer := ReverseYoung.transfer_candidate

-- Lemma 3.2
example : ReverseYoung.Statement.pairOptimal := ReverseYoung.pair_optimal_candidate

-- Theorem 3.3(i)
example : ReverseYoung.Statement.convexMixing := ReverseYoung.convex_mixing_candidate

-- Theorem 3.3(ii)
example : ReverseYoung.Statement.interiorMixing := ReverseYoung.interior_mixing_candidate

-- Theorem 3.3(iii)
example : ReverseYoung.Statement.endpointMixing := ReverseYoung.endpoint_mixing_candidate

-- Corollary 3.5
example : ReverseYoung.Statement.kernelRemainder := ReverseYoung.kernel_remainder_candidate

-- Introduction, ordinary sharp constant
example : ReverseYoung.Statement.ordinaryOptimal := ReverseYoung.ordinary_optimal_candidate

-- Remark 3.4
example : ReverseYoung.Statement.reflectionExample := ReverseYoung.reflection_example_candidate

-- Section 4, weighted normalization
example : ReverseYoung.Statement.hartleyScaling := ReverseYoung.hartley_scaling_candidate

-- Equation hartley-autocorr
example : ReverseYoung.Statement.autocorrelation := ReverseYoung.autocorrelation_candidate

-- Corollary 4.1
example : ReverseYoung.Statement.hartleyRemainder := ReverseYoung.hartley_remainder_candidate

-- Equation hartley-global-bounds
example : ReverseYoung.Statement.globalHartleyBounds := ReverseYoung.global_hartley_bounds_candidate

-- Four-point output formula
example : ReverseYoung.Statement.fourPoint := ReverseYoung.four_point_candidate

-- Equation fourpoint-quot
example : ReverseYoung.Statement.fourBound := ReverseYoung.four_bound_candidate

-- Equation domain-less-one
example : ReverseYoung.Statement.nearEndpoint := ReverseYoung.near_endpoint_candidate

-- Proposition 4.2, equivalence
example : ReverseYoung.Statement.chainIff := ReverseYoung.chain_iff_candidate

-- Proposition 4.2, output
example : ReverseYoung.Statement.chainOutput := ReverseYoung.chain_output_candidate

-- Proposition 4.3, scalar deficit
example : ReverseYoung.Statement.localDeficit := ReverseYoung.local_deficit_candidate

-- Proposition 4.3, series inequality
example : ReverseYoung.Statement.chainDeficit := ReverseYoung.chain_deficit_candidate

-- Proposition 4.3, sharpness
example : ReverseYoung.Statement.chainDeficitSharp := ReverseYoung.chain_deficit_sharp_candidate

-- Example 4.4, geometric
example : ReverseYoung.Statement.geometricBounds := ReverseYoung.geometric_bound_candidate

-- Example 4.4, boundary corrected
example : ReverseYoung.Statement.boundaryBounds := ReverseYoung.boundary_bound_candidate

-- Equation hartley-numerics, strict bounds
example : ReverseYoung.Statement.numericalBounds := ReverseYoung.numerical_bounds_candidate

-- Remark 4.5, limit
example : ReverseYoung.Statement.smallQLimit := ReverseYoung.small_q_limit_candidate

-- Remark 4.5, minimum
example : ReverseYoung.Statement.smallQMinimum := ReverseYoung.small_q_minimum_candidate

