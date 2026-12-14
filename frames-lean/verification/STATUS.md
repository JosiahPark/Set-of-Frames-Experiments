# Lean verification status: FAIL

Checked 2026-12-14 00:18 UTC at commit `9f59beb65f1d`.

- Build: FAILED
- Theorems verified with standard axioms only: 0 of 70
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
- `Frames.polyGauss_mem_V`
- `Frames.natDegree_hermiteC`
- `Frames.hermiteC_ne_zero`
- `Frames.missingProfile_mem_degreeSet`
- `Frames.missingProfile_injective`
- `Frames.degreeSet_missingHermiteSpan`

## Build errors

```
error: FramesAudit/ReflectionTrace.lean:133:41: Unknown constant `Int.emod_add_ediv`
error: FramesAudit/ReflectionTrace.lean:132:86: unsolved goals
m : ℕ
hm : 0 < m
σ : ℂ
hσ : σ ≠ 0
c : ℤ → ℂ
hc : c ∈ twisted m σ
k : ℤ
⊢ c k = c (k % ↑m + ↑m * (k / ↑m))
error: FramesAudit/ReflectionTrace.lean:156:4: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'Complex.instDivInvMonoid', which is 'noncomputable'
error: FramesAudit/ReflectionTrace.lean:170:8: Unknown constant `Int.add_emod_self`
error: FramesAudit/ReflectionTrace.lean:206:0: This instance has 2 arguments that cannot be inferred using typeclass synthesis. Specifically

  argument 2: `(hm : 0 < m)`
  argument 4: `(hσ : σ ≠ 0)`

These arguments are not instance-implicit and appear neither in another instance-implicit argument nor the return type, so they cannot be inferred using typeclass synthesis.
error: FramesAudit/ReflectionTrace.lean:259:6: Unknown identifier `inv_eq_of_eq_inv`
error: FramesAudit/ReflectionTrace.lean:258:56: unsolved goals
σ : ℂ
hσ : σ * σ = 1
⊢ σ⁻¹ = σ
error: FramesAudit/ReflectionTrace.lean:288:56: Type mismatch
  Pi.single j ?m.231 i
has type
  ?m.226 i
but is expected to have type
  ℂ
error: FramesAudit/ReflectionTrace.lean:340:56: Type mismatch
  Pi.single j ?m.223 i
has type
  ?m.218 i
but is expected to have type
  ℂ
error: build failed
/home/runner/work/Set-of-Frames-Experiments/Set-of-Frames-Experiments/frames-lean/AxiomAudit.lean:1:0: error: object file '/home/runner/work/Set-of-Frames-Experiments/Set-of-Frames-Experiments/frames-lean/.lake/build/lib/lean/FramesAudit/ReflectionTrace.olean' of module FramesAudit.ReflectionTrace does not exist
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
| FramesAudit/Windows.lean | `Frames.polyGauss_mem_V` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Windows.lean | `Frames.natDegree_hermiteC` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Windows.lean | `Frames.hermiteC_ne_zero` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Windows.lean | `Frames.missingProfile_mem_degreeSet` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Windows.lean | `Frames.missingProfile_injective` | NOT CHECKED (name not found by Lean) |
| FramesAudit/Windows.lean | `Frames.degreeSet_missingHermiteSpan` | NOT CHECKED (name not found by Lean) |
