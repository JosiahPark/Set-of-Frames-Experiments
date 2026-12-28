# Lean verification status: FAIL

Checked 2026-12-28 02:54 UTC at commit `335d8e517276`.

- Build: FAILED
- Theorems verified with standard axioms only: 0 of 264
- A theorem listed here is a result of the paper only where ROADMAP.md says so; ROADMAP.md also
  lists the results of the paper that are not proved.

## Problems

- `Frames.lt_jetMult_missing_iff`
- `Frames.one_lt_sub_iff_forall_ne`
- `Frames.jetMult_def`
- `Frames.profileMu_def`
- `Frames.missingProfile_apply`
- `Frames.jetMult_scalar`
- `Frames.le_jetMult`
- `Frames.jetMult_missingProfile`
- `Frames.profileMu_missingProfile`
- `Frames.jetMult_eq_of_le`
- `Frames.jetMult_eventually_eq`
- `Frames.jetMult_missingProfile_eq`
- `Frames.Lattice.area_pos`
- `Frames.Lattice.rect_area`
- `Frames.isFrame_iff`
- `Frames.tfShift_apply`
- `Frames.monomial_gauss_isBigO`
- `Frames.poly_gauss_isBigO`
- `Frames.polyGauss_shift_eq`
- `Frames.polyGauss_shift_isBigO`
- `Frames.summable_norm_polyGauss_shift`
- `Frames.summable_polyGauss_shift`
- `Frames.polyGauss_add`
- `Frames.polyGauss_smul`
- `Frames.polyGauss_neg_of_parity`
- `Frames.twistedTau_apply`
- `Frames.twistedTau_gaussTranslates`
- `Frames.gaussTranslates_ne_zero`
- `Frames.linearIndependent_gaussTranslates`
- `Frames.exists_int_of_exp_eq`
- `Frames.injective_exp_of_irrational`
- `Frames.injective_exp_of_rat`
- `Frames.norm_exp_gauss_shift`
- `Frames.gaussDerivPoly_natDegree_leadingCoeff`
- `Frames.iteratedDeriv_gauss`
- `Frames.gaussianSeries_def`
- `Frames.summable_theta_bound`
- `Frames.norm_gauss_term_le`
- `Frames.summable_norm_gaussianSeries_term`
- `Frames.summable_gaussianSeries_term`
- `Frames.differentiable_gaussianSeries`
- `Frames.exp_neg_sq_shift_le`
- `Frames.summable_exp_neg_sq_shift`
- `Frames.tsum_exp_neg_sq_shift_le`
- `Frames.norm_gaussianSeries_le`
- `Frames.gaussGamma_nonneg`
- `Frames.norm_iteratedDeriv_gaussianSeries_le`
- `Frames.integral_exp_int_mul_I`
- `Frames.gaussianSeries_on_line`
- `Frames.integral_gaussianSeries_on_line`
- `Frames.eq_zero_of_gaussianSeries_line_eq_zero`
- `Frames.exists_gaussianSeries_ne_zero`
- `Frames.gauss_term_add_tau`
- `Frames.gaussianSeries_add_tau`
- `Frames.gaussianSeries_sub_add_tau`
- `Frames.gaussianSeries_add_int`
- `Frames.gaussianSeries_smul`
- `Frames.gaussianSeries_add`
- `Frames.sum_card_filter_lt`
- `Frames.card_filter_lt_add_card_gap`
- `Frames.jetMult_le_sum_sub`
- `Frames.card_filter_lt_mem_profile`
- `Frames.sum_eq_jetMult_of_initial`
- `Frames.exists_initialAvoiding`
- `Frames.jetMult_sharp`
- `Frames.VanishesTo.mono`
- `Frames.VanishesTo.mul`
- `Frames.VanishesTo.add`
- `Frames.vanishesTo_const`
- `Frames.vanishesTo_zero`
- `Frames.VanishesTo.const_mul`
- `Frames.VanishesTo.sum`
- `Frames.VanishesTo.prod`
- `Frames.iteratedDeriv_iteratedDeriv_eq`
- `Frames.vanishesTo_iteratedDeriv`
- `Frames.wronskian_vanishesTo`
- `Frames.wronskian_comb`
- `Frames.differentiable_comb`
- `Frames.iteratedDeriv_comb`
- `Frames.jetL_apply`
- `Frames.jetSub_zero`
- `Frames.jetSub_succ`
- `Frames.mem_jetSub`
- `Frames.jetSub_anti`
- `Frames.jetSub_succ_of_not_jump`
- `Frames.finrank_le_finrank_inf_ker_add_one`
- `Frames.finrank_le_card_jumps`
- `Frames.exists_jetSub_eq_bot`
- `Frames.not_jump_of_relation`
- `Frames.lemma31_jets`
- `Frames.eventually_zero_of_iteratedDeriv_eq_zero`
- `Frames.wronskian_eventually_zero_of_jet_zero`
- `Frames.lemma31_order`
- `Frames.lemma31`
- `Frames.theoremC_counts_even`
- `Frames.theoremC_counts_odd`
- `Frames.theoremC_counts_k_zero`
- `Frames.sum_range_neg_one_pow`
- `Frames.missingParitySum_eq`
- `Frames.theoremE_excess_odd`
- `Frames.theoremE_excess_even_even`
- `Frames.theoremE_excess_even_odd`
- `Frames.theoremE_excess_critical_odd`
- `Frames.theoremE_excess_critical_even`
- `Frames.column_family_degenerate`
- `Frames.square_pencil_singular`
- `Frames.PencilGeneral.weight_bw`
- `Frames.PencilGeneral.degree_of_weight`
- `Frames.PencilGeneral.finite_weight`
- `Frames.PencilGeneral.mem_D`
- `Frames.PencilGeneral.fg_D`
- `Frames.PencilGeneral.finite_of_le_D`
- `Frames.PencilGeneral.finrank_D`
- `Frames.PencilGeneral.mul_mem_D`
- `Frames.PencilGeneral.comp_mul_succ`
- `Frames.PencilGeneral.comp_mul_zero`
- `Frames.PencilGeneral.setOf_mem_nil`
- `Frames.PencilGeneral.setOf_mem_cons`
- `Frames.PencilGeneral.comp_mem_span`
- `Frames.PencilGeneral.K_le_D`
- `Frames.PencilGeneral.K_nil`
- `Frames.PencilGeneral.K_cons_succ_le`
- `Frames.PencilGeneral.K_cons_zero_le`
- `Frames.PencilGeneral.map_K_le`
- `Frames.PencilGeneral.map_D_le`
- `Frames.PencilGeneral.finrank_step`
- `Frames.PencilGeneral.cd_le`
- `Frames.PencilGeneral.codim_step`
- `Frames.PencilGeneral.codim_zero`
- `Frames.PencilGeneral.cum_mono`
- `Frames.PencilGeneral.iterate_cum_mono`
- `Frames.PencilGeneral.le_cum`
- `Frames.PencilGeneral.iterate_cum_le`
- `Frames.PencilGeneral.sum_range_le_of_vanish`
- `Frames.PencilGeneral.cum_le_of_vanish`
- `Frames.PencilGeneral.chain`
- `Frames.PencilGeneral.sum_padVec`
- `Frames.PencilGeneral.padVec_injective`
- `Frames.PencilGeneral.weight_expo`
- `Frames.PencilGeneral.expo_injective`
- `Frames.PencilGeneral.card_le_finrank`
- `Frames.PencilGeneral.XX_homog`
- `Frames.PencilGeneral.form_homog`
- `Frames.PencilGeneral.aeval_form`
- `Frames.PencilGeneral.XX_mem_radical`
- `Frames.PencilGeneral.exists_ge_of_sum`
- `Frames.PencilGeneral.D_le_span`
- `Frames.PencilGeneral.forms_homog`
- `Frames.PencilGeneral.pencil_core`
- `Frames.PencilGeneral.rectangularPencilObstruction`
- `Frames.PencilGeneral.lemma51`
- `Frames.theoremC'`
- `Frames.theoremC_exact'`
- `Frames.quadGauss_pos`
- `Frames.quadGauss_pos_of_bracket`
- `Frames.two_mul_finrank_eigenspace`
- `Frames.trace_pi_eq_sum`
- `Frames.mem_twisted`
- `Frames.twisted_shift`
- `Frames.resIdx_coe`
- `Frames.twisted_decomp`
- `Frames.twistedRes_apply`
- `Frames.twistedRes_injective`
- `Frames.twistedExt_mem`
- `Frames.twistedRes_surjective`
- `Frames.twistedEquiv_apply`
- `Frames.finrank_twisted`
- `Frames.twisted_finiteDimensional`
- `Frames.twistedRefl_apply`
- `Frames.twistedHalfRefl_apply`
- `Frames.twistedRefl_invol`
- `Frames.twistedHalfRefl_invol`
- `Frames.sigma_ne_zero`
- `Frames.sigma_inv`
- `Frames.twisted_neg`
- `Frames.sum_fin_indicator`
- `Frames.trace_twistedRefl`
- `Frames.trace_twistedHalfRefl`
- `Frames.finrank_eigenspace_twistedRefl`
- `Frames.finrank_eigenspace_twistedHalfRefl`
- `Frames.polyGauss_ne_zero`
- `Frames.area_lt_one_of_frame`
- `Frames.exists_coprime_of_not_irrational`
- `Frames.theoremA_necessity`
- `Frames.theoremA_necessity_V`
- `Frames.theoremA_necessity_paper`
- `Frames.theoremA_exists_nonframe`
- `Frames.pencil_abstract`
- `Frames.exists_pencil_kernel`
- `Frames.gaussSeries_add_period`
- `Frames.gaussSeries_neg`
- `Frames.twisted_bounded`
- `Frames.sampleMap_apply`
- `Frames.sampleMap_add_poly`
- `Frames.sampleMap_smul_poly`
- `Frames.sampleMap_mem_twisted`
- `Frames.twMap_val`
- `Frames.mem_reflEig`
- `Frames.mem_halfReflEig`
- `Frames.parityPoly_add`
- `Frames.parityPoly_smul`
- `Frames.parityPoly_natDegree`
- `Frames.parityPoly_coeff`
- `Frames.parityPoly_ne_zero`
- `Frames.parityPoly_comp`
- `Frames.area_period`
- `Frames.sampleFamily_val`
- `Frames.not_frame_of_family_kernel`
- `Frames.one_le_eigDim_refl`
- `Frames.theoremC_rect_even`
- `Frames.theoremC_rect_odd`
- `Frames.degParity_comp_neg`
- `Frames.degParity_symm_parity`
- `Frames.theoremC`
- `Frames.theoremC_exact`
- `Frames.exists_common_kernel`
- `Frames.isBoundedKernel_of_span`
- `Frames.not_frame_of_kernel`
- `Frames.winMap_val`
- `Frames.isBoundedKernel_of_winMap`
- `Frames.exists_kernel_of_excess`
- `Frames.eig_cases`
- `Frames.sum_finrank_lt`
- `Frames.exists_kernel_refl`
- `Frames.exists_kernel_halfRefl`
- `Frames.reflTrace_parity`
- `Frames.halfReflTrace_parity`
- `Frames.sum_eigDim_eq_totalOutDim`
- `Frames.missingParity_cases`
- `Frames.missingParity_parity`
- `Frames.theoremE_kernel_penultimate`
- `Frames.theoremE_kernel_critical`
- `Frames.theoremE_fails_penultimate`
- `Frames.theoremE_fails_critical`
- `Frames.hermiteC_succ`
- `Frames.hermiteC_comp_neg_X`
- `Frames.hermiteDil_parity`
- `Frames.hermiteDil_ne_zero`
- `Frames.theoremE_fails_hermite_penultimate`
- `Frames.theoremE_fails_hermite_critical`
- `Frames.theoremE_fails_hermite_self`
- `Frames.polyGauss_mem_V`
- `Frames.natDegree_hermiteC`
- `Frames.hermiteC_ne_zero`
- `Frames.missingProfile_mem_degreeSet`
- `Frames.missingProfile_injective`
- `Frames.degreeSet_missingHermiteSpan`
- `Frames.wronskian_def`
- `Frames.wronskian_comp_add_const`
- `Frames.wronskian_const_mul`
- `Frames.sum_range_eq_sum_fin_ite`
- `Frames.wronskian_mul_left`
- `Frames.differentiable_gaussTranslates`
- `Frames.sum_fin_cast_mul_two`
- `Frames.sum_fin_val`
- `Frames.gaussWronskian_add_tau`
- `Frames.norm_gaussWronskian_le`
- `Frames.wronskian_congr_of_eventuallyEq`
- `Frames.wronskian_mul_left_of_analyticAt`
- `Frames.wronskian_cons_one`
- `Frames.exists_dependence_of_wronskian_eq_zero`
- `Frames.exists_wronskian_ne_zero`
- `Frames.exists_gaussWronskian_ne_zero`
- `Frames.exists_gaussWronskian_ne_zero_of_irrational`

## Build errors

```
error: FramesAudit/TheoremEFailure.lean:139:0: (deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
error: FramesAudit/TheoremEFailure.lean:169:8: (kernel) unknown constant 'Frames.exists_kernel_of_excess'
error: FramesAudit/TheoremEFailure.lean:198:8: (kernel) unknown constant 'Frames.exists_kernel_of_excess'
error: build failed
/home/runner/work/Set-of-Frames-Experiments/Set-of-Frames-Experiments/frames-lean/AxiomAudit.lean:1:0: error: object file '/home/runner/work/Set-of-Frames-Experiments/Set-of-Frames-Experiments/frames-lean/.lake/build/lib/lean/FramesAudit/TheoremEFailure.olean' of module FramesAudit.TheoremEFailure does not exist
```

## Theorems

| file | theorem | status |
|---|---|---|
| FramesAudit/AreaArithmetic.lean | `Frames.lt_jetMult_missing_iff` | NOT CHECKED (name not found by Lean) |
| FramesAudit/AreaArithmetic.lean | `Frames.one_lt_sub_iff_forall_ne` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Basic.lean | `Frames.jetMult_def` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Basic.lean | `Frames.profileMu_def` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Basic.lean | `Frames.missingProfile_apply` | NOT CHECKED (name not found by Lean) |
| FramesAudit/DegreeProfile.lean | `Frames.jetMult_scalar` | NOT CHECKED (name not found by Lean) |
| FramesAudit/DegreeProfile.lean | `Frames.le_jetMult` | NOT CHECKED (name not found by Lean) |
| FramesAudit/DegreeProfile.lean | `Frames.jetMult_missingProfile` | NOT CHECKED (name not found by Lean) |
| FramesAudit/DegreeProfile.lean | `Frames.profileMu_missingProfile` | NOT CHECKED (name not found by Lean) |
| FramesAudit/DegreeProfileLarge.lean | `Frames.jetMult_eq_of_le` | NOT CHECKED (name not found by Lean) |
| FramesAudit/DegreeProfileLarge.lean | `Frames.jetMult_eventually_eq` | NOT CHECKED (name not found by Lean) |
| FramesAudit/DegreeProfileLarge.lean | `Frames.jetMult_missingProfile_eq` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Gabor.lean | `Frames.Lattice.area_pos` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Gabor.lean | `Frames.Lattice.rect_area` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Gabor.lean | `Frames.isFrame_iff` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Gabor.lean | `Frames.tfShift_apply` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussSum.lean | `Frames.monomial_gauss_isBigO` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussSum.lean | `Frames.poly_gauss_isBigO` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussSum.lean | `Frames.polyGauss_shift_eq` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussSum.lean | `Frames.polyGauss_shift_isBigO` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussSum.lean | `Frames.summable_norm_polyGauss_shift` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussSum.lean | `Frames.summable_polyGauss_shift` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussSum.lean | `Frames.polyGauss_add` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussSum.lean | `Frames.polyGauss_smul` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussSum.lean | `Frames.polyGauss_neg_of_parity` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussTranslatesIndependent.lean | `Frames.twistedTau_apply` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussTranslatesIndependent.lean | `Frames.twistedTau_gaussTranslates` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussTranslatesIndependent.lean | `Frames.gaussTranslates_ne_zero` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussTranslatesIndependent.lean | `Frames.linearIndependent_gaussTranslates` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussTranslatesIndependent.lean | `Frames.exists_int_of_exp_eq` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussTranslatesIndependent.lean | `Frames.injective_exp_of_irrational` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussTranslatesIndependent.lean | `Frames.injective_exp_of_rat` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Gaussian.lean | `Frames.norm_exp_gauss_shift` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianDerivative.lean | `Frames.gaussDerivPoly_natDegree_leadingCoeff` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianDerivative.lean | `Frames.iteratedDeriv_gauss` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeries.lean | `Frames.gaussianSeries_def` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeries.lean | `Frames.summable_theta_bound` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeries.lean | `Frames.norm_gauss_term_le` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeries.lean | `Frames.summable_norm_gaussianSeries_term` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeries.lean | `Frames.summable_gaussianSeries_term` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeries.lean | `Frames.differentiable_gaussianSeries` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeries.lean | `Frames.exp_neg_sq_shift_le` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeries.lean | `Frames.summable_exp_neg_sq_shift` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeries.lean | `Frames.tsum_exp_neg_sq_shift_le` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeries.lean | `Frames.norm_gaussianSeries_le` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeriesDeriv.lean | `Frames.gaussGamma_nonneg` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeriesDeriv.lean | `Frames.norm_iteratedDeriv_gaussianSeries_le` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeriesNonzero.lean | `Frames.integral_exp_int_mul_I` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeriesNonzero.lean | `Frames.gaussianSeries_on_line` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeriesNonzero.lean | `Frames.integral_gaussianSeries_on_line` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeriesNonzero.lean | `Frames.eq_zero_of_gaussianSeries_line_eq_zero` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeriesNonzero.lean | `Frames.exists_gaussianSeries_ne_zero` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeriesQuasi.lean | `Frames.gauss_term_add_tau` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeriesQuasi.lean | `Frames.gaussianSeries_add_tau` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeriesQuasi.lean | `Frames.gaussianSeries_sub_add_tau` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeriesQuasi.lean | `Frames.gaussianSeries_add_int` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeriesQuasi.lean | `Frames.gaussianSeries_smul` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianSeriesQuasi.lean | `Frames.gaussianSeries_add` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetCount.lean | `Frames.sum_card_filter_lt` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetCount.lean | `Frames.card_filter_lt_add_card_gap` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetCount.lean | `Frames.jetMult_le_sum_sub` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetCountSharp.lean | `Frames.card_filter_lt_mem_profile` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetCountSharp.lean | `Frames.sum_eq_jetMult_of_initial` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetCountSharp.lean | `Frames.exists_initialAvoiding` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetCountSharp.lean | `Frames.jetMult_sharp` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.VanishesTo.mono` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.VanishesTo.mul` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.VanishesTo.add` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.vanishesTo_const` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.vanishesTo_zero` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.VanishesTo.const_mul` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.VanishesTo.sum` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.VanishesTo.prod` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.iteratedDeriv_iteratedDeriv_eq` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.vanishesTo_iteratedDeriv` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.wronskian_vanishesTo` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.wronskian_comb` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.differentiable_comb` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.iteratedDeriv_comb` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.jetL_apply` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.jetSub_zero` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.jetSub_succ` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.mem_jetSub` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.jetSub_anti` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.jetSub_succ_of_not_jump` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.finrank_le_finrank_inf_ker_add_one` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.finrank_le_card_jumps` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.exists_jetSub_eq_bot` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.not_jump_of_relation` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.lemma31_jets` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.eventually_zero_of_iteratedDeriv_eq_zero` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.wronskian_eventually_zero_of_jet_zero` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.lemma31_order` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetMultiplicity.lean | `Frames.lemma31` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ParityCounts.lean | `Frames.theoremC_counts_even` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ParityCounts.lean | `Frames.theoremC_counts_odd` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ParityCounts.lean | `Frames.theoremC_counts_k_zero` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ParityCounts.lean | `Frames.sum_range_neg_one_pow` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ParityCounts.lean | `Frames.missingParitySum_eq` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ParityCounts.lean | `Frames.theoremE_excess_odd` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ParityCounts.lean | `Frames.theoremE_excess_even_even` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ParityCounts.lean | `Frames.theoremE_excess_even_odd` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ParityCounts.lean | `Frames.theoremE_excess_critical_odd` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ParityCounts.lean | `Frames.theoremE_excess_critical_even` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstruction.lean | `Frames.column_family_degenerate` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstruction.lean | `Frames.square_pencil_singular` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.weight_bw` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.degree_of_weight` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.finite_weight` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.mem_D` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.fg_D` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.finite_of_le_D` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.finrank_D` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.mul_mem_D` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.comp_mul_succ` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.comp_mul_zero` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.setOf_mem_nil` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.setOf_mem_cons` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.comp_mem_span` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.K_le_D` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.K_nil` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.K_cons_succ_le` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.K_cons_zero_le` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.map_K_le` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.map_D_le` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.finrank_step` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.cd_le` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.codim_step` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.codim_zero` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.cum_mono` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.iterate_cum_mono` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.le_cum` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.iterate_cum_le` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.sum_range_le_of_vanish` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.cum_le_of_vanish` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.chain` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.sum_padVec` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.padVec_injective` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.weight_expo` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.expo_injective` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.card_le_finrank` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.XX_homog` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.form_homog` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.aeval_form` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.XX_mem_radical` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.exists_ge_of_sum` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.D_le_span` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.forms_homog` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.pencil_core` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.rectangularPencilObstruction` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.PencilGeneral.lemma51` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.theoremC'` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PencilObstructionGeneral.lean | `Frames.theoremC_exact'` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PositiveExample.lean | `Frames.quadGauss_pos` | NOT CHECKED (name not found by Lean) |
| FramesAudit/PositiveExample.lean | `Frames.quadGauss_pos_of_bracket` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.two_mul_finrank_eigenspace` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.trace_pi_eq_sum` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.mem_twisted` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.twisted_shift` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.resIdx_coe` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.twisted_decomp` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.twistedRes_apply` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.twistedRes_injective` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.twistedExt_mem` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.twistedRes_surjective` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.twistedEquiv_apply` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.finrank_twisted` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.twisted_finiteDimensional` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.twistedRefl_apply` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.twistedHalfRefl_apply` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.twistedRefl_invol` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.twistedHalfRefl_invol` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.sigma_ne_zero` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.sigma_inv` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.twisted_neg` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.sum_fin_indicator` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.trace_twistedRefl` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.trace_twistedHalfRefl` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.finrank_eigenspace_twistedRefl` | NOT CHECKED (name not found by Lean) |
| FramesAudit/ReflectionTrace.lean | `Frames.finrank_eigenspace_twistedHalfRefl` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremANecessity.lean | `Frames.polyGauss_ne_zero` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremANecessity.lean | `Frames.area_lt_one_of_frame` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremANecessity.lean | `Frames.exists_coprime_of_not_irrational` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremANecessity.lean | `Frames.theoremA_necessity` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremANecessity.lean | `Frames.theoremA_necessity_V` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremANecessity.lean | `Frames.theoremA_necessity_paper` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremANecessity.lean | `Frames.theoremA_exists_nonframe` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.pencil_abstract` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.exists_pencil_kernel` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.gaussSeries_add_period` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.gaussSeries_neg` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.twisted_bounded` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.sampleMap_apply` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.sampleMap_add_poly` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.sampleMap_smul_poly` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.sampleMap_mem_twisted` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.twMap_val` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.mem_reflEig` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.mem_halfReflEig` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.parityPoly_add` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.parityPoly_smul` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.parityPoly_natDegree` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.parityPoly_coeff` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.parityPoly_ne_zero` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.parityPoly_comp` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.area_period` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.sampleFamily_val` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.not_frame_of_family_kernel` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.one_le_eigDim_refl` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.theoremC_rect_even` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.theoremC_rect_odd` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.degParity_comp_neg` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.degParity_symm_parity` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.theoremC` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremC.lean | `Frames.theoremC_exact` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.exists_common_kernel` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.isBoundedKernel_of_span` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.not_frame_of_kernel` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.winMap_val` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.isBoundedKernel_of_winMap` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.exists_kernel_of_excess` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.eig_cases` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.sum_finrank_lt` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.exists_kernel_refl` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.exists_kernel_halfRefl` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.reflTrace_parity` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.halfReflTrace_parity` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.sum_eigDim_eq_totalOutDim` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.missingParity_cases` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.missingParity_parity` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.theoremE_kernel_penultimate` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.theoremE_kernel_critical` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.theoremE_fails_penultimate` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.theoremE_fails_critical` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.hermiteC_succ` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.hermiteC_comp_neg_X` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.hermiteDil_parity` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.hermiteDil_ne_zero` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.theoremE_fails_hermite_penultimate` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.theoremE_fails_hermite_critical` | NOT CHECKED (name not found by Lean) |
| FramesAudit/TheoremEFailure.lean | `Frames.theoremE_fails_hermite_self` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Windows.lean | `Frames.polyGauss_mem_V` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Windows.lean | `Frames.natDegree_hermiteC` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Windows.lean | `Frames.hermiteC_ne_zero` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Windows.lean | `Frames.missingProfile_mem_degreeSet` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Windows.lean | `Frames.missingProfile_injective` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Windows.lean | `Frames.degreeSet_missingHermiteSpan` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Wronskian.lean | `Frames.wronskian_def` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Wronskian.lean | `Frames.wronskian_comp_add_const` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Wronskian.lean | `Frames.wronskian_const_mul` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Wronskian.lean | `Frames.sum_range_eq_sum_fin_ite` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Wronskian.lean | `Frames.wronskian_mul_left` | NOT CHECKED (name not found by Lean) |
| FramesAudit/WronskianGaussian.lean | `Frames.differentiable_gaussTranslates` | NOT CHECKED (name not found by Lean) |
| FramesAudit/WronskianGaussian.lean | `Frames.sum_fin_cast_mul_two` | NOT CHECKED (name not found by Lean) |
| FramesAudit/WronskianGaussian.lean | `Frames.sum_fin_val` | NOT CHECKED (name not found by Lean) |
| FramesAudit/WronskianGaussian.lean | `Frames.gaussWronskian_add_tau` | NOT CHECKED (name not found by Lean) |
| FramesAudit/WronskianGaussian.lean | `Frames.norm_gaussWronskian_le` | NOT CHECKED (name not found by Lean) |
| FramesAudit/WronskianNonzero.lean | `Frames.wronskian_congr_of_eventuallyEq` | NOT CHECKED (name not found by Lean) |
| FramesAudit/WronskianNonzero.lean | `Frames.wronskian_mul_left_of_analyticAt` | NOT CHECKED (name not found by Lean) |
| FramesAudit/WronskianNonzero.lean | `Frames.wronskian_cons_one` | NOT CHECKED (name not found by Lean) |
| FramesAudit/WronskianNonzero.lean | `Frames.exists_dependence_of_wronskian_eq_zero` | NOT CHECKED (name not found by Lean) |
| FramesAudit/WronskianNonzero.lean | `Frames.exists_wronskian_ne_zero` | NOT CHECKED (name not found by Lean) |
| FramesAudit/WronskianNonzero.lean | `Frames.exists_gaussWronskian_ne_zero` | NOT CHECKED (name not found by Lean) |
| FramesAudit/WronskianNonzero.lean | `Frames.exists_gaussWronskian_ne_zero_of_irrational` | NOT CHECKED (name not found by Lean) |
