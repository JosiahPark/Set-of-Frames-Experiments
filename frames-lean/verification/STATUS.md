# Lean verification status: PASS

Checked 2026-12-14 01:47 UTC at commit `a209a3d4e4fb`.

- Build: ok
- Theorems verified with standard axioms only: 80 of 80
- A theorem listed here is a result of the paper only where ROADMAP.md says so; ROADMAP.md also
  lists the results of the paper that are not proved.

## Theorems

| file | theorem | status |
|---|---|---|
| FramesAudit/AreaArithmetic.lean | `Frames.lt_jetMult_missing_iff` | verified (standard axioms only) |
| FramesAudit/AreaArithmetic.lean | `Frames.one_lt_sub_iff_forall_ne` | verified (standard axioms only) |
| FramesAudit/Basic.lean | `Frames.jetMult_def` | verified (standard axioms only) |
| FramesAudit/Basic.lean | `Frames.profileMu_def` | verified (standard axioms only) |
| FramesAudit/Basic.lean | `Frames.missingProfile_apply` | verified (standard axioms only) |
| FramesAudit/DegreeProfile.lean | `Frames.jetMult_scalar` | verified (standard axioms only) |
| FramesAudit/DegreeProfile.lean | `Frames.le_jetMult` | verified (standard axioms only) |
| FramesAudit/DegreeProfile.lean | `Frames.jetMult_missingProfile` | verified (standard axioms only) |
| FramesAudit/DegreeProfile.lean | `Frames.profileMu_missingProfile` | verified (standard axioms only) |
| FramesAudit/DegreeProfileLarge.lean | `Frames.jetMult_eq_of_le` | verified (standard axioms only) |
| FramesAudit/DegreeProfileLarge.lean | `Frames.jetMult_eventually_eq` | verified (standard axioms only) |
| FramesAudit/DegreeProfileLarge.lean | `Frames.jetMult_missingProfile_eq` | verified (standard axioms only) |
| FramesAudit/Gabor.lean | `Frames.Lattice.area_pos` | verified (standard axioms only) |
| FramesAudit/Gabor.lean | `Frames.Lattice.rect_area` | verified (standard axioms only) |
| FramesAudit/Gabor.lean | `Frames.isFrame_iff` | verified (standard axioms only) |
| FramesAudit/Gabor.lean | `Frames.tfShift_apply` | verified (standard axioms only) |
| FramesAudit/GaussSum.lean | `Frames.monomial_gauss_isBigO` | verified (standard axioms only) |
| FramesAudit/GaussSum.lean | `Frames.poly_gauss_isBigO` | verified (standard axioms only) |
| FramesAudit/GaussSum.lean | `Frames.polyGauss_shift_eq` | verified (standard axioms only) |
| FramesAudit/GaussSum.lean | `Frames.polyGauss_shift_isBigO` | verified (standard axioms only) |
| FramesAudit/GaussSum.lean | `Frames.summable_norm_polyGauss_shift` | verified (standard axioms only) |
| FramesAudit/GaussSum.lean | `Frames.summable_polyGauss_shift` | verified (standard axioms only) |
| FramesAudit/GaussSum.lean | `Frames.polyGauss_add` | verified (standard axioms only) |
| FramesAudit/GaussSum.lean | `Frames.polyGauss_smul` | verified (standard axioms only) |
| FramesAudit/GaussSum.lean | `Frames.polyGauss_neg_of_parity` | verified (standard axioms only) |
| FramesAudit/Gaussian.lean | `Frames.norm_exp_gauss_shift` | verified (standard axioms only) |
| FramesAudit/GaussianDerivative.lean | `Frames.gaussDerivPoly_natDegree_leadingCoeff` | verified (standard axioms only) |
| FramesAudit/GaussianDerivative.lean | `Frames.iteratedDeriv_gauss` | verified (standard axioms only) |
| FramesAudit/JetCount.lean | `Frames.sum_card_filter_lt` | verified (standard axioms only) |
| FramesAudit/JetCount.lean | `Frames.card_filter_lt_add_card_gap` | verified (standard axioms only) |
| FramesAudit/JetCount.lean | `Frames.jetMult_le_sum_sub` | verified (standard axioms only) |
| FramesAudit/JetCountSharp.lean | `Frames.card_filter_lt_mem_profile` | verified (standard axioms only) |
| FramesAudit/JetCountSharp.lean | `Frames.sum_eq_jetMult_of_initial` | verified (standard axioms only) |
| FramesAudit/JetCountSharp.lean | `Frames.exists_initialAvoiding` | verified (standard axioms only) |
| FramesAudit/JetCountSharp.lean | `Frames.jetMult_sharp` | verified (standard axioms only) |
| FramesAudit/ParityCounts.lean | `Frames.theoremC_counts_even` | verified (standard axioms only) |
| FramesAudit/ParityCounts.lean | `Frames.theoremC_counts_odd` | verified (standard axioms only) |
| FramesAudit/ParityCounts.lean | `Frames.theoremC_counts_k_zero` | verified (standard axioms only) |
| FramesAudit/ParityCounts.lean | `Frames.sum_range_neg_one_pow` | verified (standard axioms only) |
| FramesAudit/ParityCounts.lean | `Frames.missingParitySum_eq` | verified (standard axioms only) |
| FramesAudit/ParityCounts.lean | `Frames.theoremE_excess_odd` | verified (standard axioms only) |
| FramesAudit/ParityCounts.lean | `Frames.theoremE_excess_even_even` | verified (standard axioms only) |
| FramesAudit/ParityCounts.lean | `Frames.theoremE_excess_even_odd` | verified (standard axioms only) |
| FramesAudit/ParityCounts.lean | `Frames.theoremE_excess_critical_odd` | verified (standard axioms only) |
| FramesAudit/ParityCounts.lean | `Frames.theoremE_excess_critical_even` | verified (standard axioms only) |
| FramesAudit/PencilObstruction.lean | `Frames.column_family_degenerate` | verified (standard axioms only) |
| FramesAudit/PencilObstruction.lean | `Frames.square_pencil_singular` | verified (standard axioms only) |
| FramesAudit/PositiveExample.lean | `Frames.quadGauss_pos` | verified (standard axioms only) |
| FramesAudit/PositiveExample.lean | `Frames.quadGauss_pos_of_bracket` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.two_mul_finrank_eigenspace` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.trace_pi_eq_sum` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.mem_twisted` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.twisted_shift` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.resIdx_coe` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.twisted_decomp` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.twistedRes_apply` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.twistedRes_injective` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.twistedExt_mem` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.twistedRes_surjective` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.twistedEquiv_apply` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.finrank_twisted` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.twisted_finiteDimensional` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.twistedRefl_apply` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.twistedHalfRefl_apply` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.twistedRefl_invol` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.twistedHalfRefl_invol` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.sigma_ne_zero` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.sigma_inv` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.twisted_neg` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.sum_fin_indicator` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.trace_twistedRefl` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.trace_twistedHalfRefl` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.finrank_eigenspace_twistedRefl` | verified (standard axioms only) |
| FramesAudit/ReflectionTrace.lean | `Frames.finrank_eigenspace_twistedHalfRefl` | verified (standard axioms only) |
| FramesAudit/Windows.lean | `Frames.polyGauss_mem_V` | verified (standard axioms only) |
| FramesAudit/Windows.lean | `Frames.natDegree_hermiteC` | verified (standard axioms only) |
| FramesAudit/Windows.lean | `Frames.hermiteC_ne_zero` | verified (standard axioms only) |
| FramesAudit/Windows.lean | `Frames.missingProfile_mem_degreeSet` | verified (standard axioms only) |
| FramesAudit/Windows.lean | `Frames.missingProfile_injective` | verified (standard axioms only) |
| FramesAudit/Windows.lean | `Frames.degreeSet_missingHermiteSpan` | verified (standard axioms only) |
