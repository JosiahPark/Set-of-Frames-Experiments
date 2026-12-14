# Lean verification status: FAIL

Checked 2026-12-14 02:59 UTC at commit `c7e4c06110a7`.

- Build: FAILED
- Theorems verified with standard axioms only: 0 of 155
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
error: FramesAudit/PencilObstructionGeneral.lean:106:18: Unknown identifier `coeff`
error: FramesAudit/PencilObstructionGeneral.lean:107:4: unsolved goals
case pos
a b : ℕ
g : MvPolynomial (Fin a ⊕ Fin b) ℂ
hg : IsWeightedHomogeneous (bw a b) g (1, 1)
q : MvPolynomial (Fin a ⊕ Fin b) ℂ
p : ℕ
d : Fin a ⊕ Fin b →₀ ℕ
hd : (Finsupp.weight (bw a b)) d = (p + 1, p + 1)
x : (Fin a ⊕ Fin b →₀ ℕ) × (Fin a ⊕ Fin b →₀ ℕ)
hx : x ∈ Finset.HasAntidiagonal.antidiagonal d
h0 : sorry = 0
⊢ ¬(Finsupp.weight (bw a b)) x.2 = (p, p) → g.coeff x.1 = 0 ∨ q.coeff x.2 = 0
error: FramesAudit/PencilObstructionGeneral.lean:108:8: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  ?m.148 ∈ Finset.antidiagonal ?m.145 ?m.146 ?m.147
in the target expression
  x ∈ Finset.HasAntidiagonal.antidiagonal d

case neg
a b : ℕ
g : MvPolynomial (Fin a ⊕ Fin b) ℂ
hg : IsWeightedHomogeneous (bw a b) g (1, 1)
q : MvPolynomial (Fin a ⊕ Fin b) ℂ
p : ℕ
d : Fin a ⊕ Fin b →₀ ℕ
hd : (Finsupp.weight (bw a b)) d = (p + 1, p + 1)
x : (Fin a ⊕ Fin b →₀ ℕ) × (Fin a ⊕ Fin b →₀ ℕ)
hx : x ∈ Finset.HasAntidiagonal.antidiagonal d
h0 : ¬sorry = 0
⊢ g.coeff x.1 * q.coeff x.2 = g.coeff x.1 * if (Finsupp.weight (bw a b)) x.2 = (p, p) then q.coeff x.2 else 0
error: FramesAudit/PencilObstructionGeneral.lean:122:18: Unknown identifier `coeff`
error: FramesAudit/PencilObstructionGeneral.lean:123:4: unsolved goals
case pos
a b : ℕ
g : MvPolynomial (Fin a ⊕ Fin b) ℂ
hg : IsWeightedHomogeneous (bw a b) g (1, 1)
q : MvPolynomial (Fin a ⊕ Fin b) ℂ
p : ℕ
d : Fin a ⊕ Fin b →₀ ℕ
hd : ¬(Finsupp.weight (bw a b)) d = (p + 1, p + 1)
x : (Fin a ⊕ Fin b →₀ ℕ) × (Fin a ⊕ Fin b →₀ ℕ)
hx : x ∈ Finset.HasAntidiagonal.antidiagonal d
h0 : sorry = 0
⊢ (Finsupp.weight (bw a b)) x.2 = (p, p) → g.coeff x.1 = 0 ∨ q.coeff x.2 = 0
error: FramesAudit/PencilObstructionGeneral.lean:127:8: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  ?m.211 ∈ Finset.antidiagonal ?m.208 ?m.209 ?m.210
in the target expression
  x ∈ Finset.HasAntidiagonal.antidiagonal d

case neg.hnc
a b : ℕ
g : MvPolynomial (Fin a ⊕ Fin b) ℂ
hg : IsWeightedHomogeneous (bw a b) g (1, 1)
q : MvPolynomial (Fin a ⊕ Fin b) ℂ
p : ℕ
d : Fin a ⊕ Fin b →₀ ℕ
hd : ¬(Finsupp.weight (bw a b)) d = (p + 1, p + 1)
x : (Fin a ⊕ Fin b →₀ ℕ) × (Fin a ⊕ Fin b →₀ ℕ)
hx : x ∈ Finset.HasAntidiagonal.antidiagonal d
h0 : ¬sorry = 0
h2 : (Finsupp.weight (bw a b)) x.2 = (p, p)
⊢ (Finsupp.weight (bw a b)) d = (p + 1, p + 1)
error: FramesAudit/PencilObstructionGeneral.lean:136:42: Unknown identifier `coeff_zero`
error: FramesAudit/PencilObstructionGeneral.lean:133:64: unsolved goals
a b : ℕ
g : MvPolynomial (Fin a ⊕ Fin b) ℂ
hg : IsWeightedHomogeneous (bw a b) g (1, 1)
q : MvPolynomial (Fin a ⊕ Fin b) ℂ
d : Fin a ⊕ Fin b →₀ ℕ
⊢ (if (Finsupp.weight (bw a b)) d = (0, 0) then (g * q).coeff d else 0) = (AddMonoidAlgebra.coeff 0) d
error: FramesAudit/PencilObstructionGeneral.lean:319:12: failed to synthesize instance of type class
  Module.Finite ℂ ↥(K L 0)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
error: FramesAudit/PencilObstructionGeneral.lean:385:8: unsolved goals
case nil
a b : ℕ
hL : ∀ g ∈ [], IsWeightedHomogeneous (bw a b) g (1, 1)
P : ℕ
⊢ finrank ℂ ↥(D a b P) ≤ finrank ℂ ↥(D a b P) - finrank ℂ ↥(K [] P)
error: build failed
/home/runner/work/Set-of-Frames-Experiments/Set-of-Frames-Experiments/frames-lean/AxiomAudit.lean:1:0: error: object file '/home/runner/work/Set-of-Frames-Experiments/Set-of-Frames-Experiments/frames-lean/.lake/build/lib/lean/FramesAudit/PencilObstructionGeneral.olean' of module FramesAudit.PencilObstructionGeneral does not exist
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
