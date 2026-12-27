import CoinProof.DepthCompetitor
import CoinProof.DepthAlignment
import CoinProof.DepthRealization
import CoinProof.DepthClosure
import CoinProof.DepthTrial
import CoinProof.DepthDiagonal
import CoinProof.DepthSecant
import CoinProof.DepthRoom
import CoinProof.DepthBand
import CoinProof.DepthCoinHessian
import CoinProof.DepthHessian
import CoinProof.DepthEndpoint
import CoinProof.DepthAssembly
import CoinProof.DepthExchange
import CoinProof.DepthGradient
import CoinProof.DepthDigits
import CoinProof.DepthBridge
import CoinProof.DepthVariation
import CoinProof.DepthK
import CoinProof.DepthCenter
import CoinProof.DepthSource
import CoinProof.DepthPropagation
import CoinProof.DepthCoefficient
import CoinProof.DepthLayers
import CoinProof.DepthQuadratic
import CoinProof.DepthFraction
import CoinProof.PrioritySearch
import CoinProof.DepthSmooth
import CoinProof.ReducedOptimizer
import CoinProof.ReducedAnalysis
import CoinProof.ClosingNested
import CoinProof.ReducedObjective
import CoinProof.NestedClosure
import CoinProof.NestedRealization
import CoinProof.DepthComparison
import CoinProof.ExactClosing
import CoinProof.ReducedList
import CoinProof.DepthCost
import CoinProof.PhaseCenters
import CoinProof.RowRounding
import CoinProof.Variational
import CoinProof.UniformSeries
import CoinProof.Truncation
import CoinProof.Oscillation
import CoinProof.Limit
import CoinProof.Window
import CoinProof.General
import CoinProof.Certificate
import CoinProof.Signed
import CoinProof.Phase
import CoinProof.Estimates
import CoinProof.Density
import CoinProof.Endpoints
import CoinProof.Three
import CoinProof.TwoPhase
import CoinProof.PaperClaims
import CoinProof.Pruning
import CoinProof.NearOptimal
import CoinProof.SignedRemainder
import CoinProof.ThirdOrder
import CoinProof.Refined
import CoinProof.Audit

-- General manuscript claims only; finite witnesses are optional.
#print axioms Coins.solve_iff
#print axioms Coins.blocks
#print axioms Coins.signed_total
#print axioms Coins.phase_bound
#print axioms Coins.localization
#print axioms Coins.two_prefix
#print axioms Coins.three_penalty
#print axioms Coins.two_remainder
#print axioms Coins.certify
#print axioms Coins.lower_window
#print axioms Coins.window_conclusion
#print axioms Coins.exists_optimal
#print axioms Coins.uniform_optimum
#print axioms Coins.relative_error
#print axioms Coins.leading_limit
#print axioms Coins.oscillation
#print axioms Coins.optimal_growth
#print axioms Coins.optimal_linear
#print axioms Coins.largest_linear
#print axioms Coins.cluster_iff
#print axioms Coins.J_sharp
#print axioms Coins.approx
#print axioms Coins.candidate
#print axioms Coins.twoSet_card
#print axioms Coins.two_optimal_iff
#print axioms Coins.two_refined_minimum
#print axioms Coins.two_truncated_minimum
#print axioms Coins.three_exact
#print axioms Coins.three_window
#print axioms Coins.shifted_exists
#print axioms Coins.shifted_asymptotic
#print axioms Coins.shifted_growth
#print axioms Coins.periodic_phase_bound
#print axioms Coins.periodic_phase_attain
#print axioms Coins.localization_sharp
#print axioms Coins.subsequential_limits
#print axioms Coins.prefix_total
#print axioms Coins.prefix_next
#print axioms Coins.near_optimal_iff
#print axioms Coins.relative_near_optimal_iff
#print axioms Coins.nested_phase
#print axioms Coins.quadratic_localization
#print axioms Coins.logarithmic_regime
#print axioms Coins.signed_nested_sharp
#print axioms Coins.cost_eq
#print axioms Coins.root_energy
#print axioms Coins.step_control
#print axioms Coins.ratio_cap
#print axioms Coins.rough_error
#print axioms Coins.first_localization
#print axioms Coins.initial_band
#print axioms Coins.signed_step
#print axioms Coins.nested_prefix
#print axioms Coins.J_ratioSum
#print axioms Coins.approx_cost
#print axioms Coins.intDistance_spec
#print axioms Coins.direct_lower
#print axioms Coins.phase_shift
#print axioms Coins.finish_prefix_linear
#print axioms Coins.rounded_prefix
#print axioms Coins.coin_linear
#print axioms Coins.five_candidates
#print axioms Coins.frame_eq
#print axioms Coins.cell_edge
#print axioms Coins.cell_balanced
#print axioms Coins.dual
#print axioms Coins.prefix_bounds
#print axioms Coins.prefix_lower
#print axioms Coins.geometric
#print axioms Coins.two_exact
#print axioms Coins.two_refined
#print axioms Coins.two_minimum
#print axioms Coins.triple_uniform_algebra
#print axioms Coins.finite_min_error
#print axioms Coins.shift_diff
#print axioms Coins.shift_le
#print axioms Coins.square_endpoint

#print axioms Coins.phase_stability
#print axioms Coins.three_cell_second_diff
#print axioms Coins.three_cell_curvature_pos
#print axioms Coins.near_cube_cell_delta

#print axioms Coins.lattice_transfer_energy
#print axioms Coins.lattice_transfer_gap
#print axioms Coins.lattice_endpoint_gap
#print axioms Coins.ratio_product_difference
#print axioms Coins.fourth_ratio_algebra
#print axioms Coins.circle_square_shift
#print axioms Coins.middle_priority
#print axioms Coins.offset_spread
#print axioms Coins.offset_radius
#print axioms Coins.relaxed_blocks
#print axioms Coins.column_eq
#print axioms Coins.column_correction
#print axioms Coins.tail_curvature
#print axioms Coins.tail_quotients
#print axioms Coins.fourth_exchange
#print axioms Coins.centered_rounding
#print axioms Coins.weak_product_growth
#print axioms Coins.weak_product_linear
#print axioms Coins.weak_coin_linear
#print axioms Coins.square_pair
#print axioms Coins.square_winners
#print axioms Coins.clipped_vertex
#print axioms Coins.near_cube_gap
#print axioms Coins.endpoint_bound
#print axioms Coins.radix_valid
#print axioms Coins.radix_total
#print axioms Coins.radix_power
#print axioms Coins.radix_premium
#print axioms Coins.All.imp
#print axioms Coins.Certified.optimal
#print axioms Coins.G_near
#print axioms Coins.H_abs_sub
#print axioms Coins.J_bound
#print axioms Coins.accumulates_iff_subsequence
#print axioms Coins.allocate
#print axioms Coins.best_attained
#print axioms Coins.best_iff
#print axioms Coins.bound_le
#print axioms Coins.cell_of
#print axioms Coins.center_bound
#print axioms Coins.choose_phase
#print axioms Coins.close_ratios_cost
#print axioms Coins.coin_growth
#print axioms Coins.competitive_energy
#print axioms Coins.covered
#print axioms Coins.digit_upper
#print axioms Coins.direct_upper
#print axioms Coins.discrepancy
#print axioms Coins.endpoint
#print axioms Coins.energy_bounds
#print axioms Coins.energy_eq
#print axioms Coins.energy_upper
#print axioms Coins.feasible
#print axioms Coins.finish_prefix
#print axioms Coins.fixed_eq
#print axioms Coins.frac_eq
#print axioms Coins.frac_mem
#print axioms Coins.frac_periodic
#print axioms Coins.gap_bounds
#print axioms Coins.greedy_bound
#print axioms Coins.greedy_le_ratioSum
#print axioms Coins.greedy_zero
#print axioms Coins.initial
#print axioms Coins.joinChecks
#print axioms Coins.layer_bound
#print axioms Coins.layer_eq
#print axioms Coins.layer_sharp
#print axioms Coins.lower_ratios
#print axioms Coins.mass_cons
#print axioms Coins.mass_int
#print axioms Coins.matched_phase
#print axioms Coins.mean_nn
#print axioms Coins.mem_threeSet
#print axioms Coins.mem_twoSet
#print axioms Coins.model
#print axioms Coins.monotone_total
#print axioms Coins.near_root
#print axioms Coins.near_sums
#print axioms Coins.optimal_band
#print axioms Coins.paper_window
#print axioms Coins.partial_block
#print axioms Coins.periodicP_abs_sub
#print axioms Coins.periodicP_mem
#print axioms Coins.periodic_lower
#print axioms Coins.phase_cons
#print axioms Coins.phase_dense
#print axioms Coins.phase_identity
#print axioms Coins.possible_of_valid
#print axioms Coins.power_tangent
#print axioms Coins.product_cap
#print axioms Coins.product_growth
#print axioms Coins.product_linear
#print axioms Coins.ratioProduct_pos
#print axioms Coins.room
#print axioms Coins.round_step
#print axioms Coins.save_est
#print axioms Coins.segment_total
#print axioms Coins.sound
#print axioms Coins.spread_le
#print axioms Coins.spread_nn
#print axioms Coins.suffix_total_bound
#print axioms Coins.systems_iff
#print axioms Coins.total_bound
#print axioms Coins.tri_eq
#print axioms Coins.tri_int
#print axioms Coins.tri_real
#print axioms Coins.twice_tri
#print axioms Coins.twoScore_exact
#print axioms Coins.twoSet_optimal
#print axioms Coins.two_argument_remainder
#print axioms Coins.two_phase
#print axioms Coins.two_total
#print axioms Coins.two_truncated_uniform
#print axioms Coins.two_uniform
#print axioms Coins.uniform_lower
#print axioms Coins.unit_total
#print axioms Coins.upper_two
#print axioms Coins.valid_up
#print axioms Coins.vp
#print axioms Coins.whole_blocks
#print axioms Coins.mass_nonneg
#print axioms Coins.phase_variance
#print axioms Coins.optimizer_phase
#print axioms Coins.first_row_mass
#print axioms Coins.optimizer_sum_filter
#print axioms Coins.absolute_product_cap
#print axioms Coins.simultaneous_product
#print axioms Coins.absolute_envelope
#print axioms Coins.transfer_rounding
#print axioms Coins.signed_column_step
#print axioms Coins.cutJ_bound
#print axioms Coins.cut_errors_bound
#print axioms Coins.cut_mean_bound
#print axioms Coins.cut_minimum_bound
#print axioms Coins.weighted_difference
#print axioms Coins.fits_combine
#print axioms Coins.fits_raise
#print axioms Coins.layerCap_nn
#print axioms Coins.column_series_bound
#print axioms Coins.fits_add
#print axioms Coins.correction_series_bound
#print axioms Coins.gap_series_bound
#print axioms Coins.energy_series_bound
#print axioms Coins.uniform_objective_bound
#print axioms Coins.uniform_minimum_bound
#print axioms Coins.column_constant
#print axioms Coins.column_first
#print axioms Coins.column_second
#print axioms Coins.column_subsequent
#print axioms Coins.variational_optimum
#print axioms Coins.rounding_of_distance
#print axioms Coins.eventual_row_rounding
#print axioms Coins.phase_difference_periodic
#print axioms Coins.deep_difference_periodic
#print axioms Coins.individual_phase_bound
#print axioms Coins.row_mass_control
#print axioms Coins.prefix_phase_control
#print axioms Coins.simultaneous_phase_centers
#print axioms Coins.first_row_rounding
#print axioms Coins.shift_sum_eq
#print axioms Coins.bounded_integer_shifts
#print axioms Coins.centered_shift_eq
#print axioms Coins.intDistance_lipschitz
#print axioms Coins.intDistance_translate
#print axioms Coins.phaseMaximum_translate
#print axioms Coins.phaseMaximum_lipschitz
#print axioms Coins.transfer_preserves_sum
#print axioms Coins.transfer_center
#print axioms Coins.transfer_energy
#print axioms Coins.transfer_argument
#print axioms Coins.balanced_integer_mean
#print axioms Coins.reduced_candidate_of_diameter
#print axioms Coins.center_sum_zero
#print axioms Coins.first_quotient_four
#print axioms Coins.balanced_squares
#print axioms Coins.balanced_score_equal
#print axioms Coins.depth_column_bound
#print axioms Coins.row_error_mono
#print axioms Coins.approx_column_bound
#print axioms Coins.rowCap_nonneg
#print axioms Coins.rowCap_step
#print axioms Coins.row_corrections_bound
#print axioms Coins.transfer_score_gap
#print axioms Coins.reduced_diameter
#print axioms Coins.reduced_candidate_from_comparison
#print axioms Coins.nested_round_step
#print axioms Coins.nested_sum_identity
#print axioms Coins.lag_drift_bound
#print axioms Coins.quotient_row_length
#print axioms Coins.quotient_row_sum
#print axioms Coins.top_ratio
#print axioms Coins.top_coin_lower
#print axioms Coins.prescribed_prefix
#print axioms Coins.residual_iteration
#print axioms Coins.residual_two_iterations
#print axioms Coins.forced_coordinate
#print axioms Coins.forced_coordinate_bound
#print axioms Coins.forced_remainder
#print axioms Coins.row_phase_slack
#print axioms Coins.row_phase_slack_nonneg
#print axioms Coins.row_phase_sum_filter
#print axioms Coins.reciprocal_phase_bound
#print axioms Coins.reduced_from_greedy_witnesses
#print axioms Coins.greedy_row_rounding
#print axioms Coins.digit_prefix_divmod
#print axioms Coins.fixed_digit_cost
#print axioms Coins.digit_feasible_between
#print axioms Coins.tail_polynomial_expansion
#print axioms Coins.tail_cell_recovery
#print axioms Coins.retained_at_depth
#print axioms Coins.retained_exact_ties
#print axioms Coins.phase_expand
#print axioms Coins.reduced_identity_general
#print axioms Coins.nested_phase_upper
#print axioms Coins.sharp_phase_comparison
#print axioms Coins.closing_radius_ge
#print axioms Coins.closing_band
#print axioms Coins.near_mass_bound
#print axioms Coins.finish_prescribed_prefix
#print axioms Coins.corr_constant_exact
#print axioms Coins.corr_linear_exact
#print axioms Coins.energy_constant_exact
#print axioms Coins.energy_linear_exact
#print axioms Coins.third_objective_exact
#print axioms Coins.nestedScore_near
#print axioms Coins.nested_sum_congruence
#print axioms Coins.forced_nested_phase
#print axioms Coins.free_nested_sum
#print axioms Coins.binary_row_card
#print axioms Coins.rounded_rows_card
#print axioms Coins.follow_rows_card
#print axioms Coins.bounded_final_card
#print axioms Coins.tail_cell_candidates_card
#print axioms Coins.tail_cell_candidates_complete
#print axioms Coins.terminal_candidates_card
#print axioms Coins.terminal_candidates_complete
#print axioms Coins.prescribed_admissible_row
#print axioms Coins.nested_mass_near_sum
#print axioms Coins.closed_nested_score
#print axioms Coins.reduced_nested_congruence
#print axioms Coins.actual_nested_phase_upper
#print axioms Coins.prescribed_nested_maximum
#print axioms Coins.reduced_energy_error
#print axioms Coins.quotient_center_energy_error
#print axioms Coins.adjacent_weight_error
#print axioms Coins.nested_weight_error
#print axioms Coins.reduced_actual_cost
#print axioms Coins.reduced_score_ofFn
#print axioms Coins.finite_row_cost
#print axioms Coins.finite_row_witness
#print axioms Coins.finite_row_compare
#print axioms Coins.reduced_candidate_of_actual_comparisons
#print axioms Coins.eventual_reduced_candidates
#print axioms Coins.eventual_reduced_minimum
#print axioms Coins.reduced_listed_values
#print axioms Coins.reduced_optimizer_theorem
#print axioms Coins.triangular_solve_derivative
#print axioms Coins.triangular_solve_perturbation
#print axioms Coins.normalized_coin_prefix_error
#print axioms Coins.normalized_coin_sensitivity_error
#print axioms Coins.normalized_coin_prefix_derivative
#print axioms Coins.scaled_digit_coefficient_error
#print axioms Coins.normalized_endpoint_derivative
#print axioms Coins.normalized_endpoint_mixed_derivative
#print axioms Coins.normalized_endpoint_mixed_bound
#print axioms Coins.normalized_endpoint_hessian
#print axioms Coins.row_approx_mean_error
#print axioms Coins.two_layer_row_remainder
#print axioms Coins.normalized_phase_mass_derivative
#print axioms Coins.normalized_phase_mass_gradient_error
#print axioms Coins.priority_phase_loss
#print axioms Coins.priority_of_comparison
#print axioms Coins.priority_classification
#print axioms Coins.eventual_priority_candidates
#print axioms Coins.priorityRows_mem
#print axioms Coins.priorityRows_card
#print axioms Coins.priority_initialization
#print axioms Coins.normalized_ratio_derivative
#print axioms Coins.normalized_prefix_tendsto_one
#print axioms Coins.small_power
#print axioms Coins.ratio_sensitivity_derivative
#print axioms Coins.normalized_phase_mass_hessian
#print axioms Coins.normalized_phase_mass_hessian_bound
#print axioms Coins.earlier_fraction_derivative
#print axioms Coins.earlier_fraction_bound
#print axioms Coins.earlier_sensitivity_error
#print axioms Coins.earlier_sensitivity_derivative
#print axioms Coins.earlier_mixed_error
#print axioms Coins.retained_quadratic_derivative
#print axioms Coins.retained_quadratic_gradient_error
#print axioms Coins.retained_quadratic_mixed
#print axioms Coins.retained_quadratic_hessian_error
#print axioms Coins.approx_column_next
#print axioms Coins.first_layer_error
#print axioms Coins.layer_feedback_bound
#print axioms Coins.layer_pair_error
#print axioms Coins.layer_total_error
#print axioms Coins.frozen_layer_expansion
#print axioms Coins.layer_phase_range
#print axioms Coins.lower_cost_bound
#print axioms Coins.digit_cap_nonneg
#print axioms Coins.digit_leading_bound
#print axioms Coins.first_layer_leading
#print axioms Coins.column_K_bound
#print axioms Coins.layer_pair_centered
#print axioms Coins.layers_centered
#print axioms Coins.sum_K_bound
#print axioms Coins.greedy_two_layer_expansion
#print axioms Coins.correction_partial_derivative
#print axioms Coins.small_triangular_bound
#print axioms Coins.correction_partial_error
#print axioms Coins.correction_mixed_derivative
#print axioms Coins.correction_mixed_error
#print axioms Coins.lower_multiplier_derivative
#print axioms Coins.lower_partial_derivative
#print axioms Coins.lower_multiplier_errors
#print axioms Coins.prefix_weight_derivative
#print axioms Coins.weight_partial_derivative
#print axioms Coins.quadratic_weight_derivative
#print axioms Coins.prefix_weight_estimates
#print axioms Coins.quadratic_weight_mixed_derivative
#print axioms Coins.quadratic_weight_estimates
#print axioms Coins.smooth_correction_derivative
#print axioms Coins.smooth_cost_derivative
#print axioms Coins.smooth_correction_gradient_error
#print axioms Coins.smooth_cost_gradient_error
#print axioms Coins.direct_gradient_lags
#print axioms Coins.common_shift_bound
#print axioms Coins.gradient_common_shift
#print axioms Coins.earlier_fraction_center
#print axioms Coins.active_fraction_derivative
#print axioms Coins.active_fraction_mixed
#print axioms Coins.active_fraction_estimates
#print axioms Coins.layer_term_factorization
#print axioms Coins.column_K_formula
#print axioms Coins.ClosePair.mul
#print axioms Coins.ClosePair.phase
#print axioms Coins.smooth_K_variation
#print axioms Coins.close_pair_inverse
#print axioms Coins.close_pair_centered
#print axioms Coins.triangular_pair_bound
#print axioms Coins.prefix_pair_bound
#print axioms Coins.weight_pair_bound
#print axioms Coins.centered_quadratic_weight_variation
#print axioms Coins.close_pair_constant
#print axioms Coins.close_pair_rescale
#print axioms Coins.close_pair_add
#print axioms Coins.close_pair_sum
#print axioms Coins.smooth_correction_variation
#print axioms Coins.active_fraction_variation
#print axioms Coins.interpolated_K_variation
#print axioms Coins.row_coins_length
#print axioms Coins.indexed_column
#print axioms Coins.actual_correction_sum
#print axioms Coins.actual_smooth_correction
#print axioms Coins.actual_ratio_split
#print axioms Coins.actual_row_sum
#print axioms Coins.actual_smooth_cost
#print axioms Coins.valid_row_coordinates
#print axioms Coins.greedy_smooth_expansion
#print axioms Coins.actual_phase_remainder
#print axioms Coins.passed_amount_step
#print axioms Coins.actual_normalized_prefix
#print axioms Coins.actual_prefix_weight
#print axioms Coins.actual_normalized_ratio
#print axioms Coins.actual_quadratic_weight
#print axioms Coins.actual_fraction_step
#print axioms Coins.actual_active_fraction
#print axioms Coins.interpolated_phase_actual
#print axioms Coins.smooth_correction_congr
#print axioms Coins.coin_interpolant_actual
#print axioms Coins.interpolated_phase_derivative
#print axioms Coins.coin_interpolant_derivative
#print axioms Coins.actual_coin_gradient
#print axioms Coins.coin_gradient_estimate
#print axioms Coins.greedy_interpolant_expansion
#print axioms Coins.absent_layer
#print axioms Coins.layer_squares_nonnegative
#print axioms Coins.layer_completion
#print axioms Coins.layer_score_ceiling
#print axioms Coins.scaled_layer_cost
#print axioms Coins.actual_exchange_bound
#print axioms Coins.layer_exchange_rounding
#print axioms Coins.indexed_layer_mass
#print axioms Coins.actual_phase_mass_identity
#print axioms Coins.actual_tilted_cost
#print axioms Coins.suffix_step
#print axioms Coins.assembled_remainders
#print axioms Coins.assembled_digits
#print axioms Coins.nested_remainder_choice
#print axioms Coins.digit_room
#print axioms Coins.nested_column_realization
#print axioms Coins.passed_prefix_eq
#print axioms Coins.realized_column_prefix
#print axioms Coins.free_nested_columns
#print axioms Coins.forced_column_digits
#print axioms Coins.increasing_rows_valid
#print axioms Coins.finish_realized_prefix
#print axioms Coins.first_integral_column
#print axioms Coins.retained_source_mixed_error
#print axioms Coins.retained_correction_mixed_error
#print axioms Coins.smooth_cost_mixed_error
#print axioms Coins.smooth_cost_mixed_derivative
#print axioms Coins.retained_hessian_target
#print axioms Coins.retained_source_hessian_error
#print axioms Coins.retained_first_order_bounds
#print axioms Coins.interpolated_phase_mixed
#print axioms Coins.coin_gradient_derivative
#print axioms Coins.coin_hessian_estimate
#print axioms Coins.valid_banded_coordinates
#print axioms Coins.actual_phase_unit
#print axioms Coins.greedy_digit_bounds
#print axioms Coins.greedy_top_error
#print axioms Coins.greedy_digit_center
#print axioms Coins.band_interpolation_inputs
#print axioms Coins.band_prefix_pos
#print axioms Coins.band_cost_estimates
#print axioms Coins.row_space_of_margin
#print axioms Coins.tested_phase_margin
#print axioms Coins.realize_free_row
#print axioms Coins.tested_free_construction
#print axioms Coins.endpoint_secant
#print axioms Coins.mass_endpoint_cancellation
#print axioms Coins.diagonal_search_estimates
#print axioms Coins.trial_old_digits
#print axioms Coins.trial_prefix
#print axioms Coins.trial_endpoint
#print axioms Coins.trial_coordinate
#print axioms Coins.trial_mass
#print axioms Coins.trial_ratio_bound
#print axioms Coins.trial_point_bound
#print axioms Coins.trial_mass_error
#print axioms Coins.actual_diagonal_residual
#print axioms Coins.closing_phase_estimate
#print axioms Coins.simultaneous_row_realization
#print axioms Coins.realized_ratio_band
#print axioms Coins.indexed_band_all
#print axioms Coins.deeper_mass_stability
#print axioms Coins.indexed_deeper_score
#print axioms Coins.aligned_score_error
#print axioms Coins.indexed_layer_squares
#print axioms Coins.aligned_row_competitor
