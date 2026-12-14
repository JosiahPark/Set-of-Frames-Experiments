# Lean verification status: FAIL

Checked 2026-12-14 01:52 UTC at commit `88dd4d8dba1a`.

- Build: FAILED
- Theorems verified with standard axioms only: 0 of 108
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
- `Frames.norm_exp_gauss_shift`
- `Frames.gaussDerivPoly_natDegree_leadingCoeff`
- `Frames.iteratedDeriv_gauss`
- `Frames.sum_card_filter_lt`
- `Frames.card_filter_lt_add_card_gap`
- `Frames.jetMult_le_sum_sub`
- `Frames.card_filter_lt_mem_profile`
- `Frames.sum_eq_jetMult_of_initial`
- `Frames.exists_initialAvoiding`
- `Frames.jetMult_sharp`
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
- `Frames.polyGauss_mem_V`
- `Frames.natDegree_hermiteC`
- `Frames.hermiteC_ne_zero`
- `Frames.missingProfile_mem_degreeSet`
- `Frames.missingProfile_injective`
- `Frames.degreeSet_missingHermiteSpan`

## Build errors

```
error: FramesAudit/TheoremC.lean:51:78: elaboration function for `Mathlib.Tactic.subscriptTerm` has not been implemented
  ᵥ
error: FramesAudit/TheoremC.lean:80:4: Type mismatch: After simplification, term
  h1
 has type
  (∑ x, v x • ⇑fun₀ | x => 1) = 0
but is expected to have type
  v = 0
error: FramesAudit/TheoremC.lean:81:47: elaboration function for `Mathlib.Tactic.subscriptTerm` has not been implemented
  ᵥ
error: FramesAudit/TheoremC.lean:424:65: Application type mismatch: The argument
  F
has type
  (Fin (k + 1) → ℂ) →ₗ[ℂ]
    @LinearMap ℂ ℂ Complex.instSemiring Complex.instSemiring (RingHom.id ℂ) (↥Ein) (↥Eout) Ein.addCommMonoid
      Eout.addCommMonoid Ein.module Eout.module
but is expected to have type
  (Fin (?m.511 + 1) → ℂ) →ₗ[ℂ]
    @LinearMap ℂ ℂ Complex.instSemiring Complex.instSemiring (RingHom.id ℂ) ?m.512 ?m.513 AddCommGroup.toAddCommMonoid
      AddCommGroup.toAddCommMonoid ?m.515 ?m.517
in the application
  exists_pencil_kernel hL hm ?m.522 ?m.523 F
error: FramesAudit/TheoremC.lean:465:65: Application type mismatch: The argument
  F
has type
  (Fin (k + 1) → ℂ) →ₗ[ℂ]
    @LinearMap ℂ ℂ Complex.instSemiring Complex.instSemiring (RingHom.id ℂ) (↥Ein) (↥Eout) Ein.addCommMonoid
      Eout.addCommMonoid Ein.module Eout.module
but is expected to have type
  (Fin (?m.501 + 1) → ℂ) →ₗ[ℂ]
    @LinearMap ℂ ℂ Complex.instSemiring Complex.instSemiring (RingHom.id ℂ) ?m.502 ?m.503 AddCommGroup.toAddCommMonoid
      AddCommGroup.toAddCommMonoid ?m.505 ?m.507
in the application
  exists_pencil_kernel hL hm ?m.512 ?m.513 F
error: FramesAudit/TheoremC.lean:493:9: Function expected at
  add_comp
but this term has type
  (?m.510 + ?m.511).comp ?m.512 = comp ?m.510 ?m.512 + comp ?m.511 ?m.512

Note: Expected a function because this term is being applied to the argument
  _
error: build failed
/home/runner/work/Set-of-Frames-Experiments/Set-of-Frames-Experiments/frames-lean/AxiomAudit.lean:1:0: error: object file '/home/runner/work/Set-of-Frames-Experiments/Set-of-Frames-Experiments/frames-lean/.lake/build/lib/lean/FramesAudit/TheoremC.olean' of module FramesAudit.TheoremC does not exist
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
| FramesAudit/Gaussian.lean | `Frames.norm_exp_gauss_shift` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianDerivative.lean | `Frames.gaussDerivPoly_natDegree_leadingCoeff` | NOT CHECKED (name not found by Lean) |
| FramesAudit/GaussianDerivative.lean | `Frames.iteratedDeriv_gauss` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetCount.lean | `Frames.sum_card_filter_lt` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetCount.lean | `Frames.card_filter_lt_add_card_gap` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetCount.lean | `Frames.jetMult_le_sum_sub` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetCountSharp.lean | `Frames.card_filter_lt_mem_profile` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetCountSharp.lean | `Frames.sum_eq_jetMult_of_initial` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetCountSharp.lean | `Frames.exists_initialAvoiding` | NOT CHECKED (name not found by Lean) |
| FramesAudit/JetCountSharp.lean | `Frames.jetMult_sharp` | NOT CHECKED (name not found by Lean) |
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
| FramesAudit/Windows.lean | `Frames.polyGauss_mem_V` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Windows.lean | `Frames.natDegree_hermiteC` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Windows.lean | `Frames.hermiteC_ne_zero` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Windows.lean | `Frames.missingProfile_mem_degreeSet` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Windows.lean | `Frames.missingProfile_injective` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Windows.lean | `Frames.degreeSet_missingHermiteSpan` | NOT CHECKED (name not found by Lean) |
