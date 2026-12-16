import Paper4
import P4TopGallagher
import P4TopSquareful
import P4TypeIAnnihilation
import P4AsymmetricWindow
import P4CollarClearance
import P4PartialHarvests
import P4TierOneSubblock
import Paper4CollarAndObstructions
import Paper4SieveAndClearance
import Paper4HarvestsAndSubblock

/- Complete joint foundational audit for Paper 4 (Lean 4.15.0, Mathlib 4.15.0):
   verifies that every baseline and post-handoff theorem for Paper 4 depends only on
   standard ZFC foundations {propext, Classical.choice, Quot.sound}
   (with GRH stated explicitly as the theorem premise `P4Equivalence.primitiveStrip` where conditional). -/
open GoldbachZfcReduction

-- 1. Theorem 1.1(1)-(2) (Major-Arc Folding, Collar Pruning & Concrete Gevrey-2 Type-I Annihilation)
#print axioms P4TopGallagher.uniform
#print axioms P4TopGallagher.many
#print axioms P4SquarefulPart.sqPart_ab
#print axioms P4SquarefulPart.inv_b_sqrt_sum
#print axioms P4SquarefulPart.squareful_tail_count
#print axioms P4TopSquareful.squareful_many
#print axioms P4TopSquareful.full_collar_pruning
#print axioms P4TypeIAnnihilation.phase_sub_one_lower
#print axioms P4TypeIAnnihilation.top_collar_nonresonance
#print axioms P4TypeIAnnihilation.iterated_abel_norm
#print axioms P4TypeIAnnihilation.typeI_branch_r_fold_bound
#print axioms P4TypeIAnnihilation.typeI_collar_gevrey2_kill
#print axioms Paper4CollarAndObstructions.log_log_ge_one_of_ge_sixteen
#print axioms Paper4CollarAndObstructions.collar_energy_log_log_bound
#print axioms Paper4CollarAndObstructions.theorem11_part1_master
#print axioms Paper4CollarAndObstructions.hormanderSmooth_gevrey2_all_orders
#print axioms Paper4CollarAndObstructions.concrete_hormander_typeI_collar_kill

-- 2. Theorem 1.2 (Asymmetric Window Sieves, Closed-Form Beta-Sieve, Anti-Parity & Zero-Tree Positivity)
#print axioms P4AsymmetricWindow.top_loss_lt_one_iff_balanced_gap
#print axioms P4AsymmetricWindow.chen_reversal_beats_direct_linear
#print axioms P4AsymmetricWindow.bfi_window_closed_form_margin
#print axioms P4AsymmetricWindow.arbitrary_depth_k_way_packing_iff
#print axioms P4AsymmetricWindow.omega2_alone_insufficient_sixth
#print axioms P4AsymmetricWindow.delta3_three_zone_collar_avoidance
#print axioms P4AsymmetricWindow.zero_tree_collar_excision_eta320
#print axioms P4AsymmetricWindow.zero_tree_collar_excision_eta16
#print axioms P4AsymmetricWindow.theorem12_zfc_master
#print axioms Paper4SieveAndClearance.rosserIwaniec_eta_closed_form
#print axioms Paper4SieveAndClearance.selbergUpperSieve_majorant_and_lcm
#print axioms Paper4SieveAndClearance.rough_omega_le_of_lt_pow
#print axioms Paper4SieveAndClearance.omegaCount_eq_one_iff_prime
#print axioms Paper4SieveAndClearance.antiParityKernel_properties
#print axioms Paper4SieveAndClearance.zero_tree_finite_goldbach_positivity
#print axioms Paper4SieveAndClearance.asymmetric_window_submodulus_separation

-- 3. Theorem 1.3 (Dual-Wave Split, Ramanujan Factorization, Large-Sieve L1 & Under-GRH h=0 Dispersion Closure)
#print axioms P4CollarClearance.dualWave_pythagorean
#print axioms P4CollarClearance.dualFluct_collar_uniform
#print axioms P4CollarClearance.principal_collar_ramanujan_factorization
#print axioms P4CollarClearance.top_conductor_unweighted_l1
#print axioms P4CollarClearance.top_conductor_totient_weighted_l1
#print axioms P4CollarClearance.top_conductor_vonMangoldt_shell_l1
#print axioms P4CollarClearance.h0_coprime_same_modulus
#print axioms P4CollarClearance.same_modulus_h0_block_bound
#print axioms P4CollarClearance.same_modulus_h0_dyadic_dispersion_bound
#print axioms P4CollarClearance.same_modulus_h0_five_sixths_exponent
#print axioms P4CollarClearance.cross_modulus_nonzero_freq_range
#print axioms Paper4SieveAndClearance.multiplier_coprimeBox_eq_sum
#print axioms Paper4SieveAndClearance.prime_interval_grh_character_bound
#print axioms Paper4SieveAndClearance.harman_multibox_grh_character_bound
#print axioms Paper4SieveAndClearance.under_grh_same_modulus_h0_dispersion_closure
#print axioms Paper4SieveAndClearance.top_collar_principal_character_clearance

-- 4. Theorem 1.4(1)-(3) (Heath-Brown Order-3 Six-Factor Locking, Balanced Semiprime GRH & Shifted Linear-Forms Duality)
#print axioms Paper4Obstruction.prime_only_impossible
#print axioms Paper4Obstruction.shifted_forms
#print axioms DirichletRepair.right_half_plane
#print axioms Paper4CollarAndObstructions.heath_brown_order3_identity
#print axioms Paper4CollarAndObstructions.six_factor_typeII_bilinear_grouping
#print axioms Paper4CollarAndObstructions.anti_self_dual_fourier_locking
#print axioms Paper4CollarAndObstructions.arbitrary_conductor_short_mass
#print axioms Paper4CollarAndObstructions.arbitrary_conductor_prefix_pointwise
#print axioms Paper4CollarAndObstructions.whitney_dyadic_hyperbola_bound
#print axioms Paper4CollarAndObstructions.balanced_semiprime_grh_character_bound
#print axioms Paper4CollarAndObstructions.physical_space_shifted_forms_duality
#print axioms Paper4CollarAndObstructions.theorem14_obstructions_master

-- 5. Theorem 1.5(1)-(2) (Micro-Ternary Minor-Arc GRH Saving, Liouville Envelope & Four-Quadrant Rudin-Shapiro)
#print axioms P4PartialHarvests.ternary_circle_integral
#print axioms P4PartialHarvests.micro_ternary_minor_arc_bound
#print axioms P4PartialHarvests.micro_ternary_goldbach_from_grh_arcs
#print axioms P4PartialHarvests.liouville_dirichlet_farey_envelope
#print axioms P4PartialHarvests.liouville_goldbach_bessel_L2
#print axioms P4PartialHarvests.liouville_short_interval_almost_all
#print axioms P4PartialHarvests.rudinShapiroSign_recurrences
#print axioms P4PartialHarvests.rudinShapiro_cross_term_bessel_L2
#print axioms P4PartialHarvests.four_quadrant_rudin_shapiro_goldbach
#print axioms Paper4HarvestsAndSubblock.nat_le_two_mul_totient_sq
#print axioms Paper4HarvestsAndSubblock.inv_totient_le_sqrt_two_div_sqrt
#print axioms Paper4HarvestsAndSubblock.unit_fourier_l1_le_sqrt
#print axioms Paper4HarvestsAndSubblock.minor_arc_vonMangoldt_grh_bound
#print axioms Paper4HarvestsAndSubblock.micro_ternary_minor_arc_grh_saving
#print axioms Paper4HarvestsAndSubblock.theorem15_harvests_master

-- 6. Theorem 1.6(1)-(2) (Subblock Isolation, Density Cancellation, Buchstab/Parity Gap & Tier-1 Power Saving)
#print axioms P4TierOneSubblock.roughCentered_vanish_small_prime
#print axioms P4TierOneSubblock.roughCentered_mean_zero
#print axioms P4TierOneSubblock.mod_p_floor_elimination
#print axioms P4TierOneSubblock.tier1_product_injOn
#print axioms P4TierOneSubblock.tier1_power_saving
#print axioms P4TierOneSubblock.tier1_offdiag_reduction
#print axioms Paper4HarvestsAndSubblock.subblock_cofactor_prime_collapse
#print axioms Paper4HarvestsAndSubblock.subblock_four_term_errCC_isolation
#print axioms Paper4HarvestsAndSubblock.subblock_rough_sieve_submodulus
#print axioms Paper4HarvestsAndSubblock.subblock_relative_density_cancellation
#print axioms Paper4HarvestsAndSubblock.buchstab_parity_gap_incompatibility
#print axioms Paper4HarvestsAndSubblock.six_factor_all_sub_sqrt2N
#print axioms Paper4HarvestsAndSubblock.tier1_vs_tier2_sparsity_comparison
#print axioms Paper4HarvestsAndSubblock.theorem16_subblock_master
