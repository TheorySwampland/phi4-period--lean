import Martin

-- Independent import. No challenge or extra hypotheses.
#eval Lean.versionString
#eval Lean.githash

set_option format.width 130
set_option pp.maxSteps 50000
set_option pp.proofs true

-- output/Martin/Laurent.lean
#check @Martin.Laurent
#print axioms Martin.Laurent
#check @Martin.ct
#print axioms Martin.ct
#check @Martin.moments
#print axioms Martin.moments
#check @Martin.moments_zero
#print axioms Martin.moments_zero

-- output/Martin/Saddle/Basic.lean
#check @Martin.Saddle.axis
#print axioms Martin.Saddle.axis
#check @Martin.Saddle.Rich
#print axioms Martin.Saddle.Rich
#check @Martin.Saddle.Small
#print axioms Martin.Saddle.Small
#check @Martin.Saddle.dot
#print axioms Martin.Saddle.dot
#check @Martin.Saddle.dot_axis
#print axioms Martin.Saddle.dot_axis
#check @Martin.Saddle.dot_zero
#print axioms Martin.Saddle.dot_zero
#check @Martin.Saddle.dot_add
#print axioms Martin.Saddle.dot_add
#check @Martin.Saddle.dot_neg
#print axioms Martin.Saddle.dot_neg
#check @Martin.Saddle.radius
#print axioms Martin.Saddle.radius
#check @Martin.Saddle.coord_le
#print axioms Martin.Saddle.coord_le
#check @Martin.Saddle.grid
#print axioms Martin.Saddle.grid
#check @Martin.Saddle.mem_grid
#print axioms Martin.Saddle.mem_grid
#check @Martin.Saddle.card_grid
#print axioms Martin.Saddle.card_grid
#check @Martin.Saddle.angle
#print axioms Martin.Saddle.angle
#check @Martin.Saddle.poly
#print axioms Martin.Saddle.poly
#check @Martin.Saddle.value
#print axioms Martin.Saddle.value
#check @Martin.Saddle.weight
#print axioms Martin.Saddle.weight
#check @Martin.Saddle.Centered
#print axioms Martin.Saddle.Centered
#check @Martin.Saddle.wave
#print axioms Martin.Saddle.wave
#check @Martin.Saddle.mode
#print axioms Martin.Saddle.mode
#check @Martin.Saddle.Scale
#print axioms Martin.Saddle.Scale

-- output/ResearchAtlas/Atlas0025MartinSequenceCompleteness/Definition.lean
#check @ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsShore
#print axioms ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsShore
#check @ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion
#print axioms ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion
#check @ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsSpanningTree
#print axioms ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsSpanningTree
#check @ResearchAtlas.Atlas0025MartinSequenceCompleteness.symanzik
#print axioms ResearchAtlas.Atlas0025MartinSequenceCompleteness.symanzik
#check @ResearchAtlas.Atlas0025MartinSequenceCompleteness.period
#print axioms ResearchAtlas.Atlas0025MartinSequenceCompleteness.period
#check @ResearchAtlas.Atlas0025MartinSequenceCompleteness.parallelCopies
#print axioms ResearchAtlas.Atlas0025MartinSequenceCompleteness.parallelCopies
#check @ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm
#print axioms ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm

-- output/Martin/Tuple.lean
#check @Martin.Tree
#print axioms Martin.Tree
#check @Martin.Occ
#print axioms Martin.Occ
#check @Martin.Balanced
#print axioms Martin.Balanced
#check @Martin.tupleCount
#print axioms Martin.tupleCount
#check @Martin.Ordered
#print axioms Martin.Ordered
#check @Martin.orderedCount
#print axioms Martin.orderedCount

-- output/Martin/Symanzik.lean
#check @Martin.edgeVector
#print axioms Martin.edgeVector
#check @Martin.treeVector
#print axioms Martin.treeVector
#check @Martin.psi
#print axioms Martin.psi
#check @Martin.phi
#print axioms Martin.phi
#check @Martin.tupleExponent
#print axioms Martin.tupleExponent
#check @Martin.psi_eq_sum
#print axioms Martin.psi_eq_sum
#check @Martin.phi_pow
#print axioms Martin.phi_pow
#check @Martin.tupleExponent_apply
#print axioms Martin.tupleExponent_apply
#check @Martin.tupleExponent_of_notMem
#print axioms Martin.tupleExponent_of_notMem
#check @Martin.tupleExponent_eq_zero_iff
#print axioms Martin.tupleExponent_eq_zero_iff
#check @Martin.moments_phi
#print axioms Martin.moments_phi

-- output/Martin/Chart.lean
#check @Martin.FreeEdge
#print axioms Martin.FreeEdge
#check @Martin.card_freeEdge
#print axioms Martin.card_freeEdge
#check @Martin.restrictExponent
#print axioms Martin.restrictExponent
#check @Martin.chartHom
#print axioms Martin.chartHom
#check @Martin.chartHom_single
#print axioms Martin.chartHom_single
#check @Martin.phiChart
#print axioms Martin.phiChart
#check @Martin.tupleExponent_sum
#print axioms Martin.tupleExponent_sum
#check @Martin.restrictExponent_eq_zero_iff
#print axioms Martin.restrictExponent_eq_zero_iff
#check @Martin.moments_phiChart
#print axioms Martin.moments_phiChart
#check @Martin.torusEval
#print axioms Martin.torusEval
#check @Martin.torusEval_single
#print axioms Martin.torusEval_single
#check @Martin.chartParameter
#print axioms Martin.chartParameter
#check @Martin.chartParameter_ne
#print axioms Martin.chartParameter_ne
#check @Martin.chartParameter_prod
#print axioms Martin.chartParameter_prod
#check @Martin.torusEval_chartHom
#print axioms Martin.torusEval_chartHom
#check @Martin.torusEval_psi
#print axioms Martin.torusEval_psi
#check @Martin.torusEval_phi
#print axioms Martin.torusEval_phi
#check @Martin.torusEval_phiChart
#print axioms Martin.torusEval_phiChart

-- output/Martin/Residue.lean
#check @Martin.PrimeIndex
#print axioms Martin.PrimeIndex
#check @Martin.primeFact
#print axioms Martin.primeFact
#check @Martin.eventually_prime_gt
#print axioms Martin.eventually_prime_gt
#check @Martin.regularAt
#print axioms Martin.regularAt
#check @Martin.residue
#print axioms Martin.residue
#check @Martin.eventually_regular
#print axioms Martin.eventually_regular
#check @Martin.Agree
#print axioms Martin.Agree
#check @Martin.Agree.refl
#print axioms Martin.Agree.refl
#check @Martin.Agree.zero
#print axioms Martin.Agree.zero
#check @Martin.Agree.one
#print axioms Martin.Agree.one
#check @Martin.Agree.add
#print axioms Martin.Agree.add
#check @Martin.Agree.mul
#print axioms Martin.Agree.mul
#check @Martin.Agree.pow
#print axioms Martin.Agree.pow
#check @Martin.Agree.sum
#print axioms Martin.Agree.sum
#check @Martin.Agree.nat
#print axioms Martin.Agree.nat
#check @Martin.Agree.shift
#print axioms Martin.Agree.shift
#check @Martin.Agree.factorial_zero
#print axioms Martin.Agree.factorial_zero
#check @Martin.eq_zero_of_agree
#print axioms Martin.eq_zero_of_agree
#check @Martin.eventually_eval
#print axioms Martin.eventually_eval

-- output/Martin/Lucas.lean
#check @Martin.eventually_isolated
#print axioms Martin.eventually_isolated
#check @Martin.coeff_mul_pow_prime
#print axioms Martin.coeff_mul_pow_prime
#check @Martin.mixed_lucas
#print axioms Martin.mixed_lucas
#check @Martin.shifted_lucas
#print axioms Martin.shifted_lucas
#check @Martin.moments_lucas
#print axioms Martin.moments_lucas

-- output/Martin/Digit.lean
#check @Martin.tupleExponent_bound
#print axioms Martin.tupleExponent_bound
#check @Martin.phi_pow_coeff_bound
#print axioms Martin.phi_pow_coeff_bound
#check @Martin.tupleCount_lucas
#print axioms Martin.tupleCount_lucas
#check @Martin.tupleCount_digits
#print axioms Martin.tupleCount_digits

-- output/Martin/Saddle/Graph.lean
#check @Martin.Saddle.value_eq_torusEval
#print axioms Martin.Saddle.value_eq_torusEval
#check @Martin.Saddle.steps
#print axioms Martin.Saddle.steps
#check @Martin.Saddle.small_steps
#print axioms Martin.Saddle.small_steps
#check @Martin.Saddle.poly_steps
#print axioms Martin.Saddle.poly_steps
#check @Martin.Saddle.value_steps
#print axioms Martin.Saddle.value_steps
#check @Martin.Saddle.value_steps_symanzik
#print axioms Martin.Saddle.value_steps_symanzik

-- output/Martin/Degree.lean
#check @Martin.degree_sum
#print axioms Martin.degree_sum
#check @Martin.degree_cut
#print axioms Martin.degree_cut
#check @Martin.vertex_deletion
#print axioms Martin.vertex_deletion
#check @Martin.edge_deletion
#print axioms Martin.edge_deletion
#check @Martin.sparse_deletion
#print axioms Martin.sparse_deletion

-- output/Martin/Partition.lean
#check @Martin.partition_two
#print axioms Martin.partition_two

-- output/Martin/Rank.lean
#check @Martin.potential
#print axioms Martin.potential
#check @Martin.edgeRank
#print axioms Martin.edgeRank
#check @Martin.potential_antitone
#print axioms Martin.potential_antitone
#check @Martin.potential_union
#print axioms Martin.potential_union
#check @Martin.finrank_potential_le
#print axioms Martin.finrank_potential_le
#check @Martin.edgeRank_mono
#print axioms Martin.edgeRank_mono
#check @Martin.edgeRank_submodular
#print axioms Martin.edgeRank_submodular
#check @Martin.edgeRank_le
#print axioms Martin.edgeRank_le
#check @Martin.hits_cuts_of_full_rank
#print axioms Martin.hits_cuts_of_full_rank

-- output/Martin/RankBound.lean
#check @Martin.card_le_twice_edgeRank
#print axioms Martin.card_le_twice_edgeRank

-- output/Martin/Packing.lean
#check @Martin.exists_complementary_trees
#print axioms Martin.exists_complementary_trees
#check @Martin.complementary_trees_deletion
#print axioms Martin.complementary_trees_deletion

-- output/Martin/Saddle/Replace.lean
#check @Martin.Saddle.replace
#print axioms Martin.Saddle.replace
#check @Martin.Saddle.replace_vertexSet
#print axioms Martin.Saddle.replace_vertexSet
#check @Martin.Saddle.replace_isLink
#print axioms Martin.Saddle.replace_isLink
#check @Martin.Saddle.mem_replace_iff
#print axioms Martin.Saddle.mem_replace_iff
#check @Martin.Saddle.replace_edgeSet
#print axioms Martin.Saddle.replace_edgeSet
#check @Martin.Saddle.mem_replace_induce_iff
#print axioms Martin.Saddle.mem_replace_induce_iff

-- output/Martin/Saddle/Sparse.lean
#check @Martin.Saddle.strict_sparse_deletion
#print axioms Martin.Saddle.strict_sparse_deletion
#check @Martin.Saddle.exists_replace_trees
#print axioms Martin.Saddle.exists_replace_trees

-- output/Martin/Projection.lean
#check @Martin.mem_parallel_iff
#print axioms Martin.mem_parallel_iff
#check @Martin.vertex_ncard_le_of_hits_cuts
#print axioms Martin.vertex_ncard_le_of_hits_cuts
#check @Martin.spanning_parallel_iff
#print axioms Martin.spanning_parallel_iff

-- output/Martin/Saddle/Project.lean
#check @Martin.Saddle.project_tree
#print axioms Martin.Saddle.project_tree
#check @Martin.Saddle.project_pair
#print axioms Martin.Saddle.project_pair

-- output/Martin/Order.lean
#check @Martin.TreePartition
#print axioms Martin.TreePartition
#check @Martin.TreeAssignment
#print axioms Martin.TreeAssignment
#check @Martin.TreePartition.readOrder
#print axioms Martin.TreePartition.readOrder
#check @Martin.TreePartition.orderEquiv
#print axioms Martin.TreePartition.orderEquiv
#check @Martin.TreePartition.card_assignment
#print axioms Martin.TreePartition.card_assignment
#check @Martin.orderedCount_eq_martinTerm
#print axioms Martin.orderedCount_eq_martinTerm

-- output/Martin/Lift.lean
#check @Martin.Label.Assignment
#print axioms Martin.Label.Assignment
#check @Martin.Label.Decorated
#print axioms Martin.Label.Decorated
#check @Martin.Label.expand
#print axioms Martin.Label.expand
#check @Martin.Label.mem_expand
#print axioms Martin.Label.mem_expand
#check @Martin.Label.image_expand
#print axioms Martin.Label.image_expand
#check @Martin.Label.spanning_expand
#print axioms Martin.Label.spanning_expand
#check @Martin.Label.toOrdered
#print axioms Martin.Label.toOrdered
#check @Martin.Label.injective_toOrdered
#print axioms Martin.Label.injective_toOrdered
#check @Martin.Label.surjective_toOrdered
#print axioms Martin.Label.surjective_toOrdered
#check @Martin.Label.equivOrdered
#print axioms Martin.Label.equivOrdered
#check @Martin.Label.card_assignment
#print axioms Martin.Label.card_assignment
#check @Martin.orderedCount_eq_tupleCount
#print axioms Martin.orderedCount_eq_tupleCount

-- output/Martin/Count.lean
#check @Martin.martin_count
#print axioms Martin.martin_count
#check @Martin.martin_moments
#print axioms Martin.martin_moments
#check @Martin.deletion_two_le
#print axioms Martin.deletion_two_le
#check @Martin.martin_count_deletion
#print axioms Martin.martin_count_deletion
#check @Martin.martin_moments_deletion
#print axioms Martin.martin_moments_deletion
#check @Martin.martinTerm_eq_iff_weighted_moments_eq
#print axioms Martin.martinTerm_eq_iff_weighted_moments_eq
#check @Martin.martinTerm_eq_iff_moments_eq
#print axioms Martin.martinTerm_eq_iff_moments_eq

-- output/Martin/Bound.lean
#check @Martin.balanced_pair
#print axioms Martin.balanced_pair
#check @Martin.choose_le_tupleCount
#print axioms Martin.choose_le_tupleCount
#check @Martin.tupleCount_le
#print axioms Martin.tupleCount_le
#check @Martin.choose_le_tupleCount_deletion
#print axioms Martin.choose_le_tupleCount_deletion
#check @Martin.tupleCount_pos_deletion
#print axioms Martin.tupleCount_pos_deletion
#check @Martin.moments_pos_deletion
#print axioms Martin.moments_pos_deletion
#check @Martin.martinTerm_pos_deletion
#print axioms Martin.martinTerm_pos_deletion

-- output/Martin/Saddle/Support.lean
#check @Martin.Saddle.exists_pair_difference
#print axioms Martin.Saddle.exists_pair_difference
#check @Martin.Saddle.rich_steps
#print axioms Martin.Saddle.rich_steps

-- output/Martin/Saddle/Minimum.lean
#check @Martin.Saddle.value_pos
#print axioms Martin.Saddle.value_pos
#check @Martin.Saddle.continuous_value
#print axioms Martin.Saddle.continuous_value
#check @Martin.Saddle.coord_bound
#print axioms Martin.Saddle.coord_bound
#check @Martin.Saddle.exists_minimum
#print axioms Martin.Saddle.exists_minimum
#check @Martin.Saddle.centered_of_minimum
#print axioms Martin.Saddle.centered_of_minimum
#check @Martin.Saddle.strictConvexOn_value
#print axioms Martin.Saddle.strictConvexOn_value
#check @Martin.Saddle.exists_unique_minimum
#print axioms Martin.Saddle.exists_unique_minimum

-- output/Martin/Saddle/Expansion.lean
#check @Martin.Saddle.displacement
#print axioms Martin.Saddle.displacement
#check @Martin.Saddle.displacement_bound
#print axioms Martin.Saddle.displacement_bound
#check @Martin.Saddle.moments_words
#print axioms Martin.Saddle.moments_words
#check @Martin.Saddle.dot_displacement
#print axioms Martin.Saddle.dot_displacement
#check @Martin.Saddle.wave_power
#print axioms Martin.Saddle.wave_power

-- output/Martin/Saddle/Orthogonal.lean
#check @Martin.Saddle.grid_orthogonality
#print axioms Martin.Saddle.grid_orthogonality

-- output/Martin/Saddle/Extraction.lean
#check @Martin.Saddle.fourier_extraction
#print axioms Martin.Saddle.fourier_extraction

-- output/Martin/Saddle/Taylor.lean
#check @Martin.Saddle.Centered.dot_zero
#print axioms Martin.Saddle.Centered.dot_zero
#check @Martin.Saddle.Centered.wave_bounds
#print axioms Martin.Saddle.Centered.wave_bounds
#check @Martin.Saddle.wave_taylor
#print axioms Martin.Saddle.wave_taylor

-- output/Martin/Saddle/Near.lean
#check @Martin.Saddle.abs_pow_re_sub_re_pow_le
#print axioms Martin.Saddle.abs_pow_re_sub_re_pow_le
#check @Martin.Saddle.re_pow_lower
#print axioms Martin.Saddle.re_pow_lower
#check @Martin.Saddle.re_pow_sq_lower
#print axioms Martin.Saddle.re_pow_sq_lower
#check @Martin.Saddle.mode_near
#print axioms Martin.Saddle.mode_near

-- output/Martin/Saddle/Decay.lean
#check @Martin.Saddle.wave_decay
#print axioms Martin.Saddle.wave_decay
#check @Martin.Saddle.mode_decay
#print axioms Martin.Saddle.mode_decay

-- output/Martin/Saddle/Shell.lean
#check @Martin.Saddle.shell_card
#print axioms Martin.Saddle.shell_card
#check @Martin.Saddle.shell_bound
#print axioms Martin.Saddle.shell_bound

-- output/Martin/Saddle/Window.lean
#check @Martin.Saddle.sum_bounds
#print axioms Martin.Saddle.sum_bounds

-- output/Martin/Saddle/Scale.lean
#check @Martin.Saddle.Scale.eventually_lt
#print axioms Martin.Saddle.Scale.eventually_lt
#check @Martin.Saddle.Scale.eq_of_frequently_eq
#print axioms Martin.Saddle.Scale.eq_of_frequently_eq
#check @Martin.Saddle.Scale.unique
#print axioms Martin.Saddle.Scale.unique

-- output/Martin/Saddle/Estimate.lean
#check @Martin.Saddle.scale_at_minimum
#print axioms Martin.Saddle.scale_at_minimum
#check @Martin.Saddle.identify
#print axioms Martin.Saddle.identify

-- output/Martin/Separation.lean
#check @Martin.SplitsFrom
#print axioms Martin.SplitsFrom
#check @Martin.SplitsFrom.mul_const
#print axioms Martin.SplitsFrom.mul_const
#check @Martin.SplitsFrom.mul_eval
#print axioms Martin.SplitsFrom.mul_eval
#check @Martin.SplitsFrom.insert_digit
#print axioms Martin.SplitsFrom.insert_digit
#check @Martin.SplitsFrom.group
#print axioms Martin.SplitsFrom.group

-- output/Martin/Grouping.lean
#check @Martin.moments_split
#print axioms Martin.moments_split
#check @Martin.term
#print axioms Martin.term
#check @Martin.term_split
#print axioms Martin.term_split
#check @Martin.grouping_from
#print axioms Martin.grouping_from
#check @Martin.constant_term_grouping
#print axioms Martin.constant_term_grouping

-- output/Martin/Tail.lean
#check @Martin.Agree.sub
#print axioms Martin.Agree.sub
#check @Martin.eventually_prime_mul
#print axioms Martin.eventually_prime_mul
#check @Martin.moments_prime_mul
#print axioms Martin.moments_prime_mul
#check @Martin.moments_zero_of_eventually_zero
#print axioms Martin.moments_zero_of_eventually_zero
#check @Martin.moments_eq_of_eventually_eq
#print axioms Martin.moments_eq_of_eventually_eq
#check @Martin.factorial_moments_rigidity
#print axioms Martin.factorial_moments_rigidity
#check @Martin.martin_tail
#print axioms Martin.martin_tail

-- output/Martin/Coefficient.lean
#check @Martin.coeff_psi_pow
#print axioms Martin.coeff_psi_pow
#check @Martin.martin_coefficient
#print axioms Martin.martin_coefficient
#check @Martin.martin_coefficient_deletion
#print axioms Martin.martin_coefficient_deletion
#check @Martin.card_freeEdge_deletion
#print axioms Martin.card_freeEdge_deletion
#check @Martin.martin_chart_deletion
#print axioms Martin.martin_chart_deletion

-- output/Martin/Signature.lean
#check @Martin.martin_tail_deletion
#print axioms Martin.martin_tail_deletion
#check @Martin.martin_eq_iff_size_moments
#print axioms Martin.martin_eq_iff_size_moments
#check @Martin.martin_function_eq_iff
#print axioms Martin.martin_function_eq_iff
#check @Martin.martin_tail_iff_chart
#print axioms Martin.martin_tail_iff_chart

-- output/Martin/Dimension.lean
#check @Martin.positiveValues
#print axioms Martin.positiveValues
#check @Martin.positiveValues_eq_range
#print axioms Martin.positiveValues_eq_range
#check @Martin.chart_scale
#print axioms Martin.chart_scale
#check @Martin.dimension_minimum
#print axioms Martin.dimension_minimum
#check @Martin.deletion_edge_nonempty
#print axioms Martin.deletion_edge_nonempty
#check @Martin.moments_chart_deletion
#print axioms Martin.moments_chart_deletion
#check @Martin.size_of_moments
#print axioms Martin.size_of_moments
#check @Martin.martin_iff_moments
#print axioms Martin.martin_iff_moments
#check @Martin.martin_iff_chart
#print axioms Martin.martin_iff_chart

-- output/Martin/Factorial.lean
#check @Martin.sample
#print axioms Martin.sample
#check @Martin.SplitsFrom.sample_split
#print axioms Martin.SplitsFrom.sample_split
#check @Martin.SplitsFrom.factorial_group
#print axioms Martin.SplitsFrom.factorial_group

-- output/Martin/Rational.lean
#check @Martin.clear_ratFunc
#print axioms Martin.clear_ratFunc
#check @Martin.clear_ratFunc_relation
#print axioms Martin.clear_ratFunc_relation
#check @Martin.constant_term_grouping_ratFunc
#print axioms Martin.constant_term_grouping_ratFunc

-- output/Martin/Pure.lean
#check @Martin.sample_one
#print axioms Martin.sample_one
#check @Martin.eventually_eval_ne_zero
#print axioms Martin.eventually_eval_ne_zero
#check @Martin.eval_sum_moments
#print axioms Martin.eval_sum_moments
#check @Martin.factorial_moment_cancellation
#print axioms Martin.factorial_moment_cancellation
#check @Martin.factorial_moment_independence
#print axioms Martin.factorial_moment_independence

-- output/Martin/Progression.lean
#check @Martin.SplitsFrom.insert_power_progression
#print axioms Martin.SplitsFrom.insert_power_progression
#check @Martin.SplitsFrom.group_power_progression
#print axioms Martin.SplitsFrom.group_power_progression
#check @Martin.SplitsFrom.group_progression
#print axioms Martin.SplitsFrom.group_progression
#check @Martin.SplitsFrom.group_odd_progression
#print axioms Martin.SplitsFrom.group_odd_progression

-- output/Martin/Growth.lean
#check @Martin.factorial_pow_le_martinTerm
#print axioms Martin.factorial_pow_le_martinTerm
#check @Martin.martinTerm_le_factorial_pow_mul
#print axioms Martin.martinTerm_le_factorial_pow_mul
#check @Martin.martinTerm_eventually_lt
#print axioms Martin.martinTerm_eventually_lt
#check @Martin.vertex_eq_of_infinite_martinTerm_eq
#print axioms Martin.vertex_eq_of_infinite_martinTerm_eq

-- output/Martin/Arithmetic.lean
#check @Martin.SplitsFrom.signatures_eq_of_progression
#print axioms Martin.SplitsFrom.signatures_eq_of_progression
#check @Martin.moments_eq_of_progression
#print axioms Martin.moments_eq_of_progression
#check @Martin.martin_progression
#print axioms Martin.martin_progression

-- output/Martin/Independence.lean
#check @Martin.sample_moments_inj
#print axioms Martin.sample_moments_inj
#check @Martin.factorial_grouping_progression
#print axioms Martin.factorial_grouping_progression
#check @Martin.positive_moment_cancellation
#print axioms Martin.positive_moment_cancellation
#check @Martin.sequence_cancel
#print axioms Martin.sequence_cancel

-- output/Martin/Relation.lean
#check @Martin.martin_polynomial_relation
#print axioms Martin.martin_polynomial_relation
#check @Martin.martin_rational_relation
#print axioms Martin.martin_rational_relation
#check @Martin.martin_independence
#print axioms Martin.martin_independence

-- output/Martin/Deletion/Basic.lean
#check @Martin.Deletion.block
#print axioms Martin.Deletion.block
#check @Martin.Deletion.mem_block
#print axioms Martin.Deletion.mem_block
#check @Martin.Deletion.Valid
#print axioms Martin.Deletion.Valid
#check @Martin.Deletion.Start
#print axioms Martin.Deletion.Start
#check @Martin.Deletion.Slots
#print axioms Martin.Deletion.Slots
#check @Martin.Deletion.EqualEnds
#print axioms Martin.Deletion.EqualEnds
#check @Martin.Deletion.Forces
#print axioms Martin.Deletion.Forces
#check @Martin.Deletion.Acyclic
#print axioms Martin.Deletion.Acyclic
#check @Martin.Deletion.ways
#print axioms Martin.Deletion.ways
#check @Martin.Deletion.load
#print axioms Martin.Deletion.load
#check @Martin.Deletion.Side
#print axioms Martin.Deletion.Side

-- output/Martin/Deletion/Tree.lean
#check @Martin.Deletion.tree_iff_unique
#print axioms Martin.Deletion.tree_iff_unique

-- output/Martin/Deletion/Color.lean
#check @Martin.Deletion.colorEquiv
#print axioms Martin.Deletion.colorEquiv
#check @Martin.Deletion.card_valid
#print axioms Martin.Deletion.card_valid
#check @Martin.Deletion.unique_start_iff_blockwise
#print axioms Martin.Deletion.unique_start_iff_blockwise
#check @Martin.Deletion.valid_iff_unique
#print axioms Martin.Deletion.valid_iff_unique

-- output/Martin/Deletion/Pair.lean
#check @Martin.Deletion.Interior
#print axioms Martin.Deletion.Interior
#check @Martin.Deletion.Shared
#print axioms Martin.Deletion.Shared
#check @Martin.Deletion.leftEdge
#print axioms Martin.Deletion.leftEdge
#check @Martin.Deletion.rightEdge
#print axioms Martin.Deletion.rightEdge
#check @Martin.Deletion.Choice
#print axioms Martin.Deletion.Choice

-- output/Martin/Deletion/Incidence.lean
#check @Martin.Deletion.load_add_load
#print axioms Martin.Deletion.load_add_load

-- output/Martin/Deletion/Orientation.lean
#check @Martin.Deletion.exists_sides
#print axioms Martin.Deletion.exists_sides

-- output/Martin/Deletion/Extend.lean
#check @Martin.Deletion.extend
#print axioms Martin.Deletion.extend

-- output/Martin/Deletion/Forced.lean
#check @Martin.Deletion.forced_card
#print axioms Martin.Deletion.forced_card

-- output/Martin/Deletion/Reversal.lean
#check @Martin.Deletion.ways_eq_of_forced
#print axioms Martin.Deletion.ways_eq_of_forced
#check @Martin.Deletion.ways_eq
#print axioms Martin.Deletion.ways_eq

-- output/Martin/Deletion/Cycle.lean
#check @Martin.Deletion.Side.acyclic_iff_unique
#print axioms Martin.Deletion.Side.acyclic_iff_unique

-- output/Martin/Deletion/Sum.lean
#check @Martin.Deletion.Side.sum_ways
#print axioms Martin.Deletion.Side.sum_ways

-- output/Martin/Deletion/Compare.lean
#check @Martin.Deletion.Side.count
#print axioms Martin.Deletion.Side.count
#check @Martin.Deletion.assignment_eq_of_interior_degree
#print axioms Martin.Deletion.assignment_eq_of_interior_degree

-- output/Martin/Deletion/Copy.lean
#check @Martin.Deletion.parallel_delete
#print axioms Martin.Deletion.parallel_delete
#check @Martin.Deletion.incidence_copies
#print axioms Martin.Deletion.incidence_copies
#check @Martin.Deletion.loop_copies
#print axioms Martin.Deletion.loop_copies
#check @Martin.Deletion.regular_copies
#print axioms Martin.Deletion.regular_copies
#check @Martin.Deletion.martin_as_partition
#print axioms Martin.Deletion.martin_as_partition

-- output/Martin/Deletion/Loop.lean
#check @Martin.Deletion.assignment_edge_count
#print axioms Martin.Deletion.assignment_edge_count
#check @Martin.Deletion.assignment_loopless
#print axioms Martin.Deletion.assignment_loopless
#check @Martin.Deletion.assignment_zero_of_loop
#print axioms Martin.Deletion.assignment_zero_of_loop

-- output/Martin/Deletion.lean
#check @Martin.tree_assignment_deletion_eq
#print axioms Martin.tree_assignment_deletion_eq
#check @Martin.tree_partition_deletion_eq
#print axioms Martin.tree_partition_deletion_eq
#check @Martin.martin_deletion_eq
#print axioms Martin.martin_deletion_eq
#check @Martin.chart_deletion_eq
#print axioms Martin.chart_deletion_eq

-- output/Martin/Bridge.lean
#check @Martin.moments_chart_pos
#print axioms Martin.moments_chart_pos
#check @Martin.martin_function_iff_chart
#print axioms Martin.martin_function_iff_chart
#check @Martin.martin_iff_chart_progression
#print axioms Martin.martin_iff_chart_progression
#check @Martin.martin_chart_grouping
#print axioms Martin.martin_chart_grouping
#check @Martin.martin_chart_grouping_ratFunc
#print axioms Martin.martin_chart_grouping_ratFunc

-- output/Martin/LogGrowth.lean
#check @Martin.log_growth_of_factorial_bounds
#print axioms Martin.log_growth_of_factorial_bounds
#check @Martin.martin_log_growth
#print axioms Martin.martin_log_growth

-- output/Martin/Scalar.lean
#check @Martin.constant_term_grouping_field
#print axioms Martin.constant_term_grouping_field
#check @Martin.martin_polynomial_relation_field
#print axioms Martin.martin_polynomial_relation_field
#check @Martin.martin_rational_relation_field
#print axioms Martin.martin_rational_relation_field

set_option pp.proofs false
-- Definitions used in the reported types
#print Martin.Laurent
#print Martin.ct
#print Martin.moments
#print Martin.Saddle.Rich
#print Martin.Saddle.Small
#print Martin.Saddle.value
#print Martin.Saddle.Centered
#print Martin.Saddle.Scale
#print ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsShore
#print ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion
#print ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsSpanningTree
#print ResearchAtlas.Atlas0025MartinSequenceCompleteness.symanzik
#print ResearchAtlas.Atlas0025MartinSequenceCompleteness.period
#print ResearchAtlas.Atlas0025MartinSequenceCompleteness.parallelCopies
#print ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm
#print Martin.Tree
#print Martin.Occ
#print Martin.Balanced
#print Martin.tupleCount
#print Martin.Ordered
#print Martin.orderedCount
#print Martin.edgeVector
#print Martin.treeVector
#print Martin.psi
#print Martin.phi
#print Martin.tupleExponent
#print Martin.FreeEdge
#print Martin.phiChart
#print Martin.chartParameter
#print Martin.regularAt
#print Martin.Agree
#print Martin.Saddle.steps
#print Martin.TreePartition
#print Martin.SplitsFrom
#print Martin.term
#print Martin.positiveValues
#print Martin.Deletion.Slots
#print Martin.Deletion.EqualEnds
#print Martin.Deletion.Acyclic
