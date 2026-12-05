import BooleanVerification
import ExactNorm
import Rectangular
import ResearchSupport

#print axioms Task008.booleanity
#print axioms Task008.and_consistency
#print axioms Task008.or_consistency
#print axioms Task008.polarization
#print axioms recoverSignedProduct
#print axioms analyticEnvelopeScalar
#print axioms envelopeExcessCleared
#print axioms quadraticEnvelopeCleared
#print axioms BooleanVerification.project_add
#print axioms BooleanVerification.projectType_add
#print axioms BooleanVerification.full_type_coefficient
#print axioms BooleanVerification.project_separated_product
#print axioms BooleanVerification.group_degree_split
#print axioms BooleanVerification.contract_middle
#print axioms BooleanVerification.contract_outer
#print axioms BooleanVerification.same_contraction_sum
#print axioms BooleanVerification.balanced_opposite
#print axioms BooleanVerification.balanced_opposite_ceil
#print axioms BooleanVerification.ordered_pair_accumulation
#print axioms BooleanVerification.unsat_correct
#print axioms BooleanVerification.truth_mass
#print axioms BooleanVerification.exact_count
#print axioms BooleanVerification.unique_count
#print axioms BooleanVerification.supplied_count_correct
#print axioms BooleanVerification.assignment_card
#print axioms BooleanVerification.count_upper
#print axioms BooleanVerification.count_zero
#print axioms BooleanVerification.count_full
#print axioms BooleanVerification.NormKernel.dense_exact
#print axioms BooleanVerification.Scalar.dot_failure
#print axioms BooleanVerification.Scalar.run_exact
#print axioms BooleanVerification.Scalar.run_dense
#print axioms BooleanVerification.Test.failure_left
#print axioms BooleanVerification.Test.failure_right
#print axioms BooleanVerification.Test.failure_tail
#print axioms BooleanVerification.Test.run_refines
#print axioms BooleanVerification.Test.run_dense
#print axioms BooleanVerification.verifier_refinement
#print axioms BooleanVerification.count_refinement
#print axioms BooleanVerification.verifier_dense_equivalence
#print axioms BooleanVerification.count_dense_complete
#print axioms BooleanVerification.decode_encode
#print axioms BooleanVerification.decoded_id
#print axioms BooleanVerification.Test.passes_nil
#print axioms BooleanVerification.Test.passes_cons
#print axioms BooleanVerification.lift_boolean
#print axioms BooleanVerification.accepts_iff
#print axioms BooleanVerification.acceptsZero_iff
#print axioms BooleanVerification.gate_correct
#print axioms BooleanVerification.soundness
#print axioms BooleanVerification.completeness
#print axioms BooleanVerification.bit_false
#print axioms BooleanVerification.bit_true
#print axioms BooleanVerification.bit_boolean
#print axioms BooleanVerification.bit_and
#print axioms BooleanVerification.bit_or
#print axioms BooleanVerification.bit_not
#print axioms BooleanVerification.Vector.sum_zero_term
#print axioms BooleanVerification.Vector.norm_zero
#print axioms BooleanVerification.Vector.input_consistency
#print axioms BooleanVerification.Vector.constant_consistency
#print axioms BooleanVerification.Vector.not_consistency
#print axioms BooleanVerification.Vector.output_consistency
#print axioms BooleanVerification.Vector.mass_of_supported
#print axioms BooleanVerification.Vector.padded_booleanity
#print axioms BooleanVerification.Vector.and_consistency
#print axioms BooleanVerification.Vector.or_consistency
#print axioms BooleanVerification.Vector.polarization
#print axioms BooleanVerification.Vector.exact_half
#print axioms ExactNorm.combine_success_capped
#print axioms ExactNorm.signed_sum_bound
#print axioms ExactNorm.pair_abs
#print axioms ExactNorm.Circuit.checkedDenote_capped
#print axioms ExactNorm.Circuit.guards_cap_factors
#print axioms ExactNorm.Circuit.signed_partial_bound
#print axioms ExactNorm.Circuit.denote_missing
#print axioms ExactNorm.Circuit.coeff_abs_le
#print axioms ExactNorm.Circuit.denote_bound
#print axioms ExactNorm.Circuit.qBound_step
#print axioms ExactNorm.Circuit.qBound_mono
#print axioms ExactNorm.Circuit.two_le_base
#print axioms ExactNorm.Circuit.quotient_bound
#print axioms ExactNorm.Circuit.bound_cap
#print axioms ExactNorm.Circuit.light_cap
#print axioms ExactNorm.Circuit.quotient_cap
#print axioms ExactNorm.Circuit.attached_cap
#print axioms ExactNorm.represented_exact
#print axioms ExactNorm.represented_verifier_refinement
#print axioms ExactNorm.Split.join_left
#print axioms ExactNorm.Split.join_right
#print axioms ExactNorm.Split.sum_join
#print axioms ExactNorm.Split.card_join
#print axioms ExactNorm.sum_swap
#print axioms ExactNorm.Circuit.factors_balanced
#print axioms ExactNorm.Circuit.factor_value
#print axioms ExactNorm.Circuit.frontier_correct
#print axioms ExactNorm.Circuit.marker_count
#print axioms ExactNorm.Circuit.output_heavy
#print axioms ExactNorm.Circuit.leaf_light_scalar
#print axioms ExactNorm.Circuit.leaf_light_var
#print axioms ExactNorm.Circuit.mul_card
#print axioms ExactNorm.Circuit.other_light
#print axioms ExactNorm.Circuit.quotient_skip
#print axioms ExactNorm.Circuit.quotient_add
#print axioms ExactNorm.Circuit.quotient_marker
#print axioms ExactNorm.Circuit.quotient_extend_left
#print axioms ExactNorm.Circuit.quotient_extend_right
#print axioms ExactNorm.Circuit.heavy_expansion
#print axioms ExactNorm.Circuit.quotient_local
#print axioms ExactNorm.Circuit.quotient_restrict
#print axioms ExactNorm.Circuit.quotient_width
#print axioms ExactNorm.bounded_spec
#print axioms ExactNorm.combine_spec
#print axioms ExactNorm.success_capped
#print axioms ExactNorm.add_temporary
#print axioms ExactNorm.mul_temporary
#print axioms ExactNorm.Circuit.checkedDenote_spec
#print axioms ExactNorm.Circuit.checkedQuotient_spec
#print axioms ExactNorm.Circuit.checkedAttached_spec
#print axioms ExactNorm.Circuit.literal_ok
#print axioms ExactNorm.Circuit.stage_ok
#print axioms ExactNorm.Circuit.factors_ok
#print axioms ExactNorm.Circuit.guards_ok
#print axioms ExactNorm.Circuit.guarded_exact
#print axioms ExactNorm.Circuit.guarded_promised
#print axioms ExactNorm.Circuit.path_count_bound
#print axioms ExactNorm.Circuit.path_count_circuit
#print axioms ExactNorm.Regions.full
#print axioms ExactNorm.Regions.ab
#print axioms ExactNorm.Regions.ce
#print axioms ExactNorm.Regions.ac
#print axioms ExactNorm.Regions.be
#print axioms ExactNorm.Regions.card_split
#print axioms ExactNorm.Regions.eligible
#print axioms ExactNorm.pack_restrict
#print axioms ExactNorm.unpacked_inner
#print axioms ExactNorm.middle_correct
#print axioms ExactNorm.outer_correct
#print axioms ExactNorm.pair_correct
#print axioms ExactNorm.Circuit.schoolbook_correct
#print axioms ExactNorm.coord_empty
#print axioms ExactNorm.empty_group_norm_zero
#print axioms ExactNorm.coord_singleton
#print axioms ExactNorm.coord_bound
#print axioms ExactNorm.triple_counts_bound
#print axioms ExactNorm.Circuit.light_cells
#print axioms ExactNorm.Circuit.quotient_cells
#print axioms ExactNorm.Circuit.factor_cells
#print axioms ExactNorm.Circuit.light_labels_bound
#print axioms ExactNorm.Circuit.quotient_labels_bound
#print axioms ExactNorm.Circuit.ordered_pairs_bound
#print axioms ExactNorm.lookup_tabulate
#print axioms ExactNorm.tabulate_count
#print axioms ExactNorm.Term.store_eq
#print axioms ExactNorm.Circuit.stored_eq
#print axioms ExactNorm.Agrees.mono
#print axioms ExactNorm.extend_restrict
#print axioms ExactNorm.Circuit.denote_local
#print axioms ExactNorm.Circuit.add_shapes
#print axioms ExactNorm.Circuit.mul_shapes
#print axioms ExactNorm.Circuit.coeff_add
#print axioms ExactNorm.Circuit.coeff_mul
#print axioms Rectangular.Witness.map_valid
#print axioms Rectangular.commonDen_pos
#print axioms Rectangular.clear_cast
#print axioms Rectangular.scale_pos
#print axioms Rectangular.cleared_scalar
#print axioms Rectangular.cleared_exact
#print axioms Rectangular.sum_product_finset
#print axioms Rectangular.sum_product
#print axioms Rectangular.sum_swap
#print axioms Rectangular.trans_mm
#print axioms Rectangular.Witness.check_iff
#print axioms Rectangular.Witness.expand
#print axioms Rectangular.Witness.correct
#print axioms Rectangular.Witness.rotate_valid
#print axioms Rectangular.Witness.transpose_valid
#print axioms Rectangular.strassen_valid
#print axioms Rectangular.strassen_correct
#print axioms Rectangular.block_scaled
#print axioms Rectangular.block_correct
#print axioms Rectangular.mm_cast_int
#print axioms Rectangular.Plan.runInteger_correct
#print axioms Rectangular.accelerated_pair
#print axioms Rectangular.accelerated_norm
#print axioms Rectangular.guarded_agree
#print axioms Rectangular.guarded_accelerated_exact
#print axioms Rectangular.Shape.turn_legal
#print axioms Rectangular.Shape.flipFirst_balanced
#print axioms Rectangular.Shape.flipSecond_balanced
#print axioms Rectangular.Shape.exchange_balanced
#print axioms Rectangular.Shape.putMinimum_spec
#print axioms Rectangular.Shape.orient_spec
#print axioms Rectangular.Shape.r_interval
#print axioms Rectangular.U_first
#print axioms Rectangular.U_second
#print axioms Rectangular.U_symm
#print axioms Rectangular.U_zero
#print axioms Rectangular.excess_identity
#print axioms Rectangular.final_factorization
#print axioms Rectangular.denominator_positive
#print axioms Rectangular.analytic_first
#print axioms Rectangular.analytic_second
#print axioms Rectangular.analytic_bound
#print axioms Rectangular.shape_eq
#print axioms Rectangular.normalized_intervals
#print axioms Rectangular.mix_feasible
#print axioms Rectangular.hull_forward
#print axioms Rectangular.exact_hull
#print axioms Rectangular.vertex_feasible
#print axioms Rectangular.vertex_extreme
#print axioms Rectangular.vertex_values
#print axioms Rectangular.vertex_bound
#print axioms Rectangular.Shape.Balanced.nonnegative
#print axioms Rectangular.Shape.scale_nonnegative
#print axioms Rectangular.Shape.plus_nonnegative
#print axioms Rectangular.analytic_implication
#print axioms Rectangular.weighted_interpolation
#print axioms Rectangular.vertex_implication_normalized
#print axioms Rectangular.normalize
#print axioms Rectangular.vertex_implication
#print axioms Rectangular.cleared_block_exact
#print axioms Rectangular.runStack_correct
#print axioms Rectangular.leafCalls_product
#print axioms Rectangular.cutShape_balanced
#print axioms Rectangular.cut_flipFirst
#print axioms Rectangular.cut_flipSecond
#print axioms Rectangular.cut_exchange
#print axioms Rectangular.flip_term_value
#print axioms Rectangular.exchange_term_dot
#print axioms Rectangular.orient_terms
#print axioms Rectangular.padding_dimensions
#print axioms Rectangular.sameWitnessPlan_valid
#print axioms Rectangular.Witness.tensor_coefficient
#print axioms Rectangular.Witness.tensor_valid
#print axioms Rectangular.Witness.tensor_terms
#print axioms Rectangular.Witness.restrict_valid
#print axioms Rectangular.pad_at
#print axioms Rectangular.pad_outside_column
#print axioms Rectangular.crop_mm_pad
#print axioms Rectangular.Plan.correct

#check Task008.booleanity
#check Task008.and_consistency
#check Task008.or_consistency
#check Task008.polarization
#check recoverSignedProduct
#check analyticEnvelopeScalar
#check envelopeExcessCleared
#check quadraticEnvelopeCleared
#check BooleanVerification.project_add
#check BooleanVerification.projectType_add
#check BooleanVerification.full_type_coefficient
#check BooleanVerification.project_separated_product
#check BooleanVerification.group_degree_split
#check BooleanVerification.contract_middle
#check BooleanVerification.contract_outer
#check BooleanVerification.same_contraction_sum
#check BooleanVerification.balanced_opposite
#check BooleanVerification.balanced_opposite_ceil
#check BooleanVerification.ordered_pair_accumulation
#check BooleanVerification.unsat_correct
#check BooleanVerification.truth_mass
#check BooleanVerification.exact_count
#check BooleanVerification.unique_count
#check BooleanVerification.supplied_count_correct
#check BooleanVerification.assignment_card
#check BooleanVerification.count_upper
#check BooleanVerification.count_zero
#check BooleanVerification.count_full
#check BooleanVerification.NormKernel.dense_exact
#check BooleanVerification.Scalar.dot_failure
#check BooleanVerification.Scalar.run_exact
#check BooleanVerification.Scalar.run_dense
#check BooleanVerification.Test.failure_left
#check BooleanVerification.Test.failure_right
#check BooleanVerification.Test.failure_tail
#check BooleanVerification.Test.run_refines
#check BooleanVerification.Test.run_dense
#check BooleanVerification.verifier_refinement
#check BooleanVerification.count_refinement
#check BooleanVerification.verifier_dense_equivalence
#check BooleanVerification.count_dense_complete
#check BooleanVerification.decode_encode
#check BooleanVerification.decoded_id
#check BooleanVerification.Test.passes_nil
#check BooleanVerification.Test.passes_cons
#check BooleanVerification.lift_boolean
#check BooleanVerification.accepts_iff
#check BooleanVerification.acceptsZero_iff
#check BooleanVerification.gate_correct
#check BooleanVerification.soundness
#check BooleanVerification.completeness
#check BooleanVerification.bit_false
#check BooleanVerification.bit_true
#check BooleanVerification.bit_boolean
#check BooleanVerification.bit_and
#check BooleanVerification.bit_or
#check BooleanVerification.bit_not
#check BooleanVerification.Vector.sum_zero_term
#check BooleanVerification.Vector.norm_zero
#check BooleanVerification.Vector.input_consistency
#check BooleanVerification.Vector.constant_consistency
#check BooleanVerification.Vector.not_consistency
#check BooleanVerification.Vector.output_consistency
#check BooleanVerification.Vector.mass_of_supported
#check BooleanVerification.Vector.padded_booleanity
#check BooleanVerification.Vector.and_consistency
#check BooleanVerification.Vector.or_consistency
#check BooleanVerification.Vector.polarization
#check BooleanVerification.Vector.exact_half
#check ExactNorm.combine_success_capped
#check ExactNorm.signed_sum_bound
#check ExactNorm.pair_abs
#check ExactNorm.Circuit.checkedDenote_capped
#check ExactNorm.Circuit.guards_cap_factors
#check ExactNorm.Circuit.signed_partial_bound
#check ExactNorm.Circuit.denote_missing
#check ExactNorm.Circuit.coeff_abs_le
#check ExactNorm.Circuit.denote_bound
#check ExactNorm.Circuit.qBound_step
#check ExactNorm.Circuit.qBound_mono
#check ExactNorm.Circuit.two_le_base
#check ExactNorm.Circuit.quotient_bound
#check ExactNorm.Circuit.bound_cap
#check ExactNorm.Circuit.light_cap
#check ExactNorm.Circuit.quotient_cap
#check ExactNorm.Circuit.attached_cap
#check ExactNorm.represented_exact
#check ExactNorm.represented_verifier_refinement
#check ExactNorm.Split.join_left
#check ExactNorm.Split.join_right
#check ExactNorm.Split.sum_join
#check ExactNorm.Split.card_join
#check ExactNorm.sum_swap
#check ExactNorm.Circuit.factors_balanced
#check ExactNorm.Circuit.factor_value
#check ExactNorm.Circuit.frontier_correct
#check ExactNorm.Circuit.marker_count
#check ExactNorm.Circuit.output_heavy
#check ExactNorm.Circuit.leaf_light_scalar
#check ExactNorm.Circuit.leaf_light_var
#check ExactNorm.Circuit.mul_card
#check ExactNorm.Circuit.other_light
#check ExactNorm.Circuit.quotient_skip
#check ExactNorm.Circuit.quotient_add
#check ExactNorm.Circuit.quotient_marker
#check ExactNorm.Circuit.quotient_extend_left
#check ExactNorm.Circuit.quotient_extend_right
#check ExactNorm.Circuit.heavy_expansion
#check ExactNorm.Circuit.quotient_local
#check ExactNorm.Circuit.quotient_restrict
#check ExactNorm.Circuit.quotient_width
#check ExactNorm.bounded_spec
#check ExactNorm.combine_spec
#check ExactNorm.success_capped
#check ExactNorm.add_temporary
#check ExactNorm.mul_temporary
#check ExactNorm.Circuit.checkedDenote_spec
#check ExactNorm.Circuit.checkedQuotient_spec
#check ExactNorm.Circuit.checkedAttached_spec
#check ExactNorm.Circuit.literal_ok
#check ExactNorm.Circuit.stage_ok
#check ExactNorm.Circuit.factors_ok
#check ExactNorm.Circuit.guards_ok
#check ExactNorm.Circuit.guarded_exact
#check ExactNorm.Circuit.guarded_promised
#check ExactNorm.Circuit.path_count_bound
#check ExactNorm.Circuit.path_count_circuit
#check ExactNorm.Regions.full
#check ExactNorm.Regions.ab
#check ExactNorm.Regions.ce
#check ExactNorm.Regions.ac
#check ExactNorm.Regions.be
#check ExactNorm.Regions.card_split
#check ExactNorm.Regions.eligible
#check ExactNorm.pack_restrict
#check ExactNorm.unpacked_inner
#check ExactNorm.middle_correct
#check ExactNorm.outer_correct
#check ExactNorm.pair_correct
#check ExactNorm.Circuit.schoolbook_correct
#check ExactNorm.coord_empty
#check ExactNorm.empty_group_norm_zero
#check ExactNorm.coord_singleton
#check ExactNorm.coord_bound
#check ExactNorm.triple_counts_bound
#check ExactNorm.Circuit.light_cells
#check ExactNorm.Circuit.quotient_cells
#check ExactNorm.Circuit.factor_cells
#check ExactNorm.Circuit.light_labels_bound
#check ExactNorm.Circuit.quotient_labels_bound
#check ExactNorm.Circuit.ordered_pairs_bound
#check ExactNorm.lookup_tabulate
#check ExactNorm.tabulate_count
#check ExactNorm.Term.store_eq
#check ExactNorm.Circuit.stored_eq
#check ExactNorm.Agrees.mono
#check ExactNorm.extend_restrict
#check ExactNorm.Circuit.denote_local
#check ExactNorm.Circuit.add_shapes
#check ExactNorm.Circuit.mul_shapes
#check ExactNorm.Circuit.coeff_add
#check ExactNorm.Circuit.coeff_mul
#check Rectangular.Witness.map_valid
#check Rectangular.commonDen_pos
#check Rectangular.clear_cast
#check Rectangular.scale_pos
#check Rectangular.cleared_scalar
#check Rectangular.cleared_exact
#check Rectangular.sum_product_finset
#check Rectangular.sum_product
#check Rectangular.sum_swap
#check Rectangular.trans_mm
#check Rectangular.Witness.check_iff
#check Rectangular.Witness.expand
#check Rectangular.Witness.correct
#check Rectangular.Witness.rotate_valid
#check Rectangular.Witness.transpose_valid
#check Rectangular.strassen_valid
#check Rectangular.strassen_correct
#check Rectangular.block_scaled
#check Rectangular.block_correct
#check Rectangular.mm_cast_int
#check Rectangular.Plan.runInteger_correct
#check Rectangular.accelerated_pair
#check Rectangular.accelerated_norm
#check Rectangular.guarded_agree
#check Rectangular.guarded_accelerated_exact
#check Rectangular.Shape.turn_legal
#check Rectangular.Shape.flipFirst_balanced
#check Rectangular.Shape.flipSecond_balanced
#check Rectangular.Shape.exchange_balanced
#check Rectangular.Shape.putMinimum_spec
#check Rectangular.Shape.orient_spec
#check Rectangular.Shape.r_interval
#check Rectangular.U_first
#check Rectangular.U_second
#check Rectangular.U_symm
#check Rectangular.U_zero
#check Rectangular.excess_identity
#check Rectangular.final_factorization
#check Rectangular.denominator_positive
#check Rectangular.analytic_first
#check Rectangular.analytic_second
#check Rectangular.analytic_bound
#check Rectangular.shape_eq
#check Rectangular.normalized_intervals
#check Rectangular.mix_feasible
#check Rectangular.hull_forward
#check Rectangular.exact_hull
#check Rectangular.vertex_feasible
#check Rectangular.vertex_extreme
#check Rectangular.vertex_values
#check Rectangular.vertex_bound
#check Rectangular.Shape.Balanced.nonnegative
#check Rectangular.Shape.scale_nonnegative
#check Rectangular.Shape.plus_nonnegative
#check Rectangular.analytic_implication
#check Rectangular.weighted_interpolation
#check Rectangular.vertex_implication_normalized
#check Rectangular.normalize
#check Rectangular.vertex_implication
#check Rectangular.cleared_block_exact
#check Rectangular.runStack_correct
#check Rectangular.leafCalls_product
#check Rectangular.cutShape_balanced
#check Rectangular.cut_flipFirst
#check Rectangular.cut_flipSecond
#check Rectangular.cut_exchange
#check Rectangular.flip_term_value
#check Rectangular.exchange_term_dot
#check Rectangular.orient_terms
#check Rectangular.padding_dimensions
#check Rectangular.sameWitnessPlan_valid
#check Rectangular.Witness.tensor_coefficient
#check Rectangular.Witness.tensor_valid
#check Rectangular.Witness.tensor_terms
#check Rectangular.Witness.restrict_valid
#check Rectangular.pad_at
#check Rectangular.pad_outside_column
#check Rectangular.crop_mm_pad
#check Rectangular.Plan.correct
#print Rectangular.Shape.Balanced
#print Rectangular.Shape.Oriented
#print Rectangular.ExponentLaws
#print Rectangular.MinEnvelope
#print Rectangular.Witness.Valid
#print ExactNorm.Circuit.Promised
#print BooleanVerification.NormKernel.Exact
