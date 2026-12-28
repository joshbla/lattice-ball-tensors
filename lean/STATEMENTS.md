# Statements of the paper and the Lean theorems that prove them

All Lean names are in the namespace `LatticeBall`, under `LatticeBall/*.lean`. Table 1 (`tab:overview`) summarises the regimes proved by the theorems listed below.

| Section | Statement | Lean |
|---|---|---|
| 1 | Definition 1.1 (`def:ball-tensor`), Equation (1) (`eq:border-chain`), reduced model, cropping, Equation (4) (`eq:tip-split`) | `Basic.lean`: `ballTensor`, `border_chain`, `*_ballTensor_eq_redBallTensor`, `*_ballTensorIn`, `tip_split`; polarization prose noted below |
| 2 | Lemma 2.1 (`lem:nested-flat`) | `Flattenings.lean`: `nested_flatteningRank`, `cutFlatteningRank_ballTensor_field_indep`, `cutFlatteningRank_ballTensor_le_min` |
| 2 | Proposition 2.2 (`prop:four-square-flat`) | `Flattenings.lean`: `cutFlatteningRank_ballTensor_of_four_le_sub`, `cutFlatteningRank_ballTensor_of_four_le`, `cutFlatteningRank_one_of_five_le`, `cutFlatteningRank_two_of_six_le`, `cutFlatteningRank_three_of_seven_le`, `cutFlatteningRank_three_of_seven_le_isBigO`, `cutFlatteningRank_middle_of_eight_le`; Landau asymptotic cited externally |
| 2 | Proposition 2.3 (`prop:single-axis`) | `Flattenings.lean`: `cutFlatteningRank_one_of_four_le` |
| 2 | Proposition 2.4 (`prop:universal-ub`) | `Flattenings.lean`: `symBorderRank_ballTensor_le`, `symBorderRank_redBallTensor_le` |
| 2 | Corollary 2.5 (`cor:d8-border`) | `Flattenings.lean`: `d8_borderRank_eq` |
| 2 | Lemma 2.6 (`lem:gap-disjoint`) | `Squares.lean`: `gap_disjoint`, `IsGap.add_ne_sq`, `sub_gap_mem_levelSet_three` |
| 2 | Proposition 2.7 (`prop:33-rank`) | `Flattenings.lean`: `cutFlatteningRank_three_six`, `cutFlatteningRank_three_six_isBigO` |
| 2 | Proposition 2.8 (`prop:22-23-rank`) | `Flattenings.lean`: `cutFlatteningRank_two_four`, `cutFlatteningRank_two_five`, `two_three_collision_step`, `two_three_collision_odd`, `cutFlatteningRank_two_five_odd_le_nine`, `two_three_collision_eleven_explicit`, `cutFlatteningRank_two_five_eleven_lt`; `Squares.lean`: `gap_no_three_consecutive` |
| 2 | Proposition 2.9 (`prop:tt-tight`) | `Flattenings.lean`: `TTDecomposition.cutFlatteningRank_le`, `ballTTDecomposition`, `tt_tight_of_eight_le` |
| 2 | Example ($d=8, R=10$ TT profile) | `Flattenings.lean`: `card_levelSet_*_ten`, `example_d8_R10_profile` |
| 3 | Lemma 3.1 (`lem:koszul`) | `Koszul.lean`: `koszulPhi_rank_le_two_mul_cpRank`, `koszulPhi_rank_le_two_mul_borderRank`, `koszulPsi_rank` |
| 3 | Lemma 3.2 (`lem:block-elim`) | `Koszul.lean`: `koszul_block_elim_of_bounded`, `d7_block_elim`, `d7_interior_block_elim` |
| 3 | Lemma 3.3 (`lem:unimodular-P`) | `Koszul.lean`: `gapQ_triangular`, `gapQ_det`, `gapLeftInverse_mul`, `gapP_rank`, `gapPBlocks_leftInverse`, `d7GapP_rank`, `d7InteriorGapP_rank` |
| 3 | Theorem 3.4 (`thm:d7-border`) | `LowDimBorder.lean`: `d7_borderRank_eq`, combining `d7_borderRank_ge` in `Koszul.lean` and `symBorderRank_ballTensor_le` in `Flattenings.lean` |
| 3 | Proposition 3.5 (`prop:non-generic`) and Equation (10) (`eq:g-rec`) | `Squares.lean`: `gapCount_four_mul`, `gapCount_four_mul_sub_one`; `Koszul.lean`: `sliceLinComb_rank_le`, `gapCount_71`, `gapCount_71_scaled`, `sliceLinComb_non_generic` |
| 3 | §3.2 finite claims ($1 \le R \le 14$ witness; five smallest $R \le 200$) | `FiniteCerts.lean`: `sliceLinComb_full`, `gap_search` |
| 4 | Lemma 4.1 (`lem:primitives`) | `LowDimBorder.lean`: `primitive_a_le`, `primitive_a_eq`, `primitive_b_sum`, `primitive_b_deriv`, `primitive_c`, `primitive_d` |
| 4 | Theorem 4.2 (`thm:r2-border`) and Table 2 (`tab:r2-border`) | `LowDimBorder.lean`: `r2_borderRank_eq`, `r2BorderRankValue` |
| 4 | Lemma 4.3 (`lem:mod4-ball`) | `LowDimBorder.lean`: `mod4_ball_even_3`, `mod4_ball_even_4`, `mod4_ball_even_5`, `mod4_ball_even_6`, `mod4_ball_even_mod4`, `mod4_ball_odd_uniform` [all odd $R \ge 1$ including $R=1$], `mod4_ball_odd` |
| 4 | Lemma 4.4 (`lem:mod8-sphere`) | `LowDimBorder.lean`: `mod8_sphere_3`, `mod8_sphere_4`, `mod8_sphere_5`, `mod8_sphere_6` |
| 4 | Theorem 4.5 (`thm:sharpness-d7`) | `LowDimBorder.lean`: `sharpness_d7`, `sharpness_d7_strict`, `d7_is_smallest_threshold` |
| 4 | Theorem 4.6 (`thm:d6-dyadic`) | `LowDimBorder.lean`: `d6_dyadic_borderRank_eq`, `d6_dyadic_tower_ub` |
| 4 | Remark 4.7 (`rem:d6-small`) | `LowDimBorder.lean`: `d6_small_exact`, `d6_seven_bounds`, `d6_nine_bounds` |
| 4 | Theorem 4.8 (`thm:d345-ub`) | `LowDimBorder.lean`: `d5_borderRank_ub`, `d4_borderRank_ub`, `d3_mod4_ub`, `d3_r3_borderRank_eq`, `d3_missing_levels_ub`, `d3_missing_levels_asymptotic`, `d3_slice_cpRank_ub`, `d3_slice_asymptotic`, `d3_r5_slice_coincidence`, `d3_ah_ceil_formula`, `d3_ah_limit`, `d3_ah_conditional_ub`; Alexander–Hirschowitz secant-filling cited externally as explicit hypothesis `CubicSecantFills` |
| 4 | Theorem 4.9 (`thm:nonmonotone`) | `LowDimBorder.lean`: `d5_nonmonotone` |
| 4 | Theorem 4.10 (`thm:koszul-ceiling`) | `Koszul.lean`: `koszul_ceiling_nat`, `koszul_ceiling` |
| 4 | Corollary 4.11 (`cor:koszul-barriers`) | `Koszul.lean`: `koszul_barriers`, `card_levelSet_two_le_three_core` — holds for all $R \ge 1$; Landau $o(R^2)$ asymptotic for $m_2$ cited externally |
| 4 | Table 3 (`tab:d6-border`), Table 4 (`tab:d54-border`), Table 5 (`tab:d3-border`) | `FiniteCerts.lean`: `d6_flattening_table`, `d345_flattening_table`, `diskSliceSum_table`, `cubicAH_table`, `d5_koszul3_table`, `d3_koszul3_table`, `d3_koszul5_table`; `PaperGlue.lean`: `tab_d6_border_complete`, `tab_d5_border_complete`, `tab_d4_border_complete`, `tab_d3_border_complete`, `tab_d3_sliceCP_complete`, `tab_d3_ah_conditional_complete` |
| 5 | §5 superlinear arbitrary-filling counterexample ($R=3, d=2n$) | `Elimination.lean`: `superlinear_filling` |
| 5 | Lemma 5.1 (`lem:dec-elim`) | `Elimination.lean`: `dec_elim`, `eliminate_tips`, `shrink_to` |
| 5 | Lemma 5.2 (`lem:block-elim-cp`) | `Elimination.lean`: `block_elim_cp` |
| 5 | Lemma 5.3 (`lem:leftover`) | `Elimination.lean`: `leftover_absorption`, `tipForm_waring` |
| 5 | Theorem 5.4 (`thm:r2-exact`) | `Elimination.lean`: `r2_rational_waring`, `r2_exact_cp_waring`, `r2_exact_rat`, `r2_exact_real`, `r2_exact_complex`, `r2_boundaryNonzero_lb`, `r2_fullSupport_lb`, `r2_tipOnly_exact`, `r2_tipOnly_ub` |
| 5 | Remark 5.5 (`rem:r2-precedent`)(a) (diagonal rescaling / truncated Gaussian) | `Basic.lean`: `cpRank_diagScale`, `waringRank_diagScale`, `*_truncatedGaussian` |
| 5 | Lemma 5.6 (`lem:nonmax-sq`) | `Squares.lean`: `nonmax_four_squares`, `nonmax_three_squares_iff` |
| 5 | Theorem 5.7 (`thm:block-lb`) | `BlockLB.lean`: `block_lb`, `block_lb_d8`, `block_lb_d8_mod3`, `E8_ge`, `u2_floor`, `u3_floor`, `u4_floor` |
| 5 | Equation (13) (`eq:lb-slope`) and refined boxes ($[5,4,2]$ at $R=6$, $[9,6,4]$ at $R=10$) | `BlockLB.lean`: `K3_slope_asymptotic`, `K3_two`; `FiniteCerts.lean`: `refined_six`, `refined_ten`, `refined_hundred`, `E4_ten` |
| 5 | Theorem 5.8 (`thm:curve-ub`) | `JointScaling.lean`: `curve_ub_rat`, `curve_ub_charZero`, `curve_ub`, `curve_ub_gap`, `curve_ub_complex` |
| 5 | Corollary 5.9 (`cor:joint-theta`) | `JointScaling.lean`: `joint_theta_lower`, `joint_theta_upper`, `joint_slope_ratio` |
| 5 | Table 6 (`tab:slopes`) | `FiniteCerts.lean`: `slope_table`, `semigroup_table`, `refined_six`, `refined_ten` |
| 5 | Remark 5.10 (`rem:real-obstruction`) | `JointScaling.lean`: `real_curve_even`, `real_curve_odd`, `reciprocal_node_obstruction_symm`, `reciprocal_node_obstruction` |
| 5 | Theorem 5.11 (`thm:r3`) and Table 7 (`tab:r3`) | `JointScaling.lean`: `r3_exact_*`, `r3_boundary_*`, `r3_complex_*`, `r3_rational_*`, `r3_seven`, `r3_lower*`; `PaperGlue.lean`: `r3_exact_d3_with_border`, `r3_exact_d6_factor_two`, `tab_r3_border_ranks` |
| 5 | Theorem 5.12 (`thm:d7-gap`) | `JointScaling.lean`: `d7_gap`, `d7_strict_gap_eq`, `d7_strict_gap` |
| 5 | Theorem 5.14 (`thm:lowdim-gaps`) | `JointScaling.lean`: `r1_*`, `E6_*`, `d3_lower`; `PaperGlue.lean`: `r2_strict_gaps`, `d6_strict_gaps_small`, `d6_strict_gaps_dyadic` |

## External results

Checked against Mathlib `v4.33.1`:

| Result | Status in `LatticeBall` | Used by |
|---|---|---|
| Lagrange's four-square theorem | in Mathlib (`Nat.sum_four_squares`) | Proposition 2.2 (`prop:four-square-flat`), Theorem 5.7 (`thm:block-lb`) |
| Legendre's three-square theorem | proved in `LatticeBall/LegendreThreeSquares.lean` (adapted from Apache-2.0 mathlib4 PR #46696 at `a1e1fe540642c0da7956c79a2edb36479f30f630`, using Mathlib's Dirichlet `PrimesInAP` and Jacobi quadratic reciprocity; zero `sorry`, standard axioms only) | Proposition 2.2 (`prop:four-square-flat`)(c), Proposition 2.7 (`prop:33-rank`), Proposition 2.8 (`prop:22-23-rank`), Theorem 3.4 (`thm:d7-border`), Lemma 5.6 (`lem:nonmax-sq`), Theorem 5.7 (`thm:block-lb`), Theorem 5.12 (`thm:d7-gap`) |
| Generalized Vandermonde / Descartes' rule of signs | proved directly via Rolle's theorem in `LowDimBorder.lean` (`genVandermonde_det_ne_zero`) and `JointScaling.lean` (`generalized_vandermonde_ne_zero`) | Theorem 4.8 (`thm:d345-ub`)(c)(ii), Theorem 5.8 (`thm:curve-ub`)(a) |
| Landau's theorem (cardinality of $L_2$ is $\sim K N / \sqrt{\log N}$) | external analytic number theory citation (not in Mathlib); exact $L_2$-cardinality flattening equalities and barriers formalised | Proposition 2.2 (`prop:four-square-flat`)(b), Corollary 4.11 (`cor:koszul-barriers`)(b)–(d) |
| Alexander–Hirschowitz theorem | external algebraic geometry citation (not in Mathlib); algebraic $R=5$ slice-coincidence reduction, ceiling formula, and $(1/6)R^2$ limit formalised; bound stated conditionally on `CubicSecantFills` | Theorem 4.8 (`thm:d345-ub`)(c)(iv), Table 5 AH column |
| Carlini–Catalisano–Geramita monomial Waring rank formula | external citation in prose illustration (`tensor.tex` line 1274) | prose comparison after Corollary 5.9 (`cor:joint-theta`) |

## Where the paper's proofs differ from Lean

- **Coordinate tensors instead of multivariate polynomials:** `LatticeBall` works directly on symmetric coordinate tensors `(Fin d → Fin (R + 1)) → F` without passing through `MvPolynomial`, so the general polarization isomorphism and multinomial prose formulas Equation (2) (`eq:ball-poly`) / Equation (3) (`eq:sphere-poly`) are bypassed; every rank equality and bound is proved directly on `ballTensor`, `redBallTensor`, and `sphereTensor`.
- **Small-prime kernel certificates vs. $1{,}000{,}003 / 1{,}000{,}033$:** In `LowDimBorder.lean` (`d5_nonmonotone`) and `FiniteCerts.lean` (`sliceLinComb_full`, `d5_koszul3_table`, `d3_koszul3_table`, `d3_koszul5_table`), the exact same characteristic-0 and complex rank lower bounds are certified in Lean's kernel via small-prime witnesses (`p ∈ {2, 3, 5, 7}`) rather than modulo `1,000,003` and `1,000,033` (which remain checked independently in `check_tensor.ts`).
- **Corollary 4.11 (`cor:koszul-barriers`)(d):** Lean proves `|L_2| ≤ R^2 + 1 - 2g(R^2)` for *every* $R \ge 1$ (`card_levelSet_two_le_three_core`), strictly stronger than the paper's "for sufficiently large $R$".
