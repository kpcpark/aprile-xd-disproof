import AprileXd

/-!
Axiom audit script for `AprileXd`.
Verifies that all 31 principal theorems across the 7 implementation modules and
the barrel summary depend exclusively on the standard Lean 4 axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero custom axioms.
-/

#print axioms AprileXd.rank_U_eq_rank_S_add_kerInterCol
#print axioms AprileXd.kerInterCol_le_nullity
#print axioms AprileXd.gammaAprile_padding_eq
#print axioms AprileXd.fourier_motzkin_farkas
#print axioms AprileXd.affine_farkas_system
#print axioms AprileXd.polyhedralEF_to_nonnegFact
#print axioms AprileXd.nonnegFact_to_polyhedralEF
#print axioms AprileXd.theorem1_xd_total_eq
#print axioms AprileXd.theorem1_xd_extra_eq
#print axioms AprileXd.theorem1_xd_extra_le_gammaAprile
#print axioms AprileXd.theorem2_codim1_bipartite_ker_dim
#print axioms AprileXd.theorem2_simplicial_general_position
#print axioms AprileXd.blockDiag_factorization_decompose
#print axioms AprileXd.slackMatrix_freeJoin_eq_blockDiag
#print axioms AprileXd.xdExtra_freeJoin_le
#print axioms AprileXd.exists_eps_clustered_sidon_pair
#print axioms AprileXd.aprilePolarRows_strict_support
#print axioms AprileXd.aprilePolytope_xdExtra_le_one
#print axioms AprileXd.step32_normalized_lift_and_graphs
#print axioms AprileXd.k33_locks_to_curve
#print axioms AprileXd.two_sided_lens_disjoint
#print axioms AprileXd.kst_k33_free_bound
#print axioms AprileXd.step34_maximal_curves
#print axioms AprileXd.step35_bootstrap_m_zero
#print axioms AprileXd.free_z_projective_rigidity
#print axioms AprileXd.B8_row_exclusion
#print axioms AprileXd.step37_no_nullity_le_one
#print axioms AprileXd.theorem3_aprile_disproof
#print axioms AprileXd.theorem4_global_affine_minorant
#print axioms AprileXd.theorem4_linear_gap
#print axioms AprileXd.main_aprile_xd_summary
