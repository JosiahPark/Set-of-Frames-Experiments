# Frame sets: Lean verification

[![Roadmap: which results of the paper are proved in Lean, and the status of every work item](docs/roadmap.svg)](ROADMAP.md)

**[Interactive map](https://claude.ai/artifact/66UjTACFWPVFs3n5aobyG8)** (external link, claude.ai): the same roadmap. Selecting an item shows its full
statement, its Lean file, its verified theorems and what it needs. CI redraws the picture after every verified build
of `main`. The repository also has the interactive page itself at [`docs/roadmap.html`](docs/roadmap.html), which
reads ROADMAP.md and the status live from `main` when it is opened in a browser from a downloaded copy.

This folder holds a Lean 4 + Mathlib (v4.35.0) project, `FramesAudit`, that formalizes results of

> *Sharp universal frame criteria and missing-Hermite multiwindow systems*, Checkpoint 3 (4 Nov 2026),
> [`../frame-sets-checkpoint-03.pdf`](../frame-sets-checkpoint-03.pdf).

It follows the conventions of the stealth project's `stealth-lean/`: one file per roadmap item, no `sorry`
or escape hatches, an axiom audit after every build, and unproved statements of the paper allowed only as
named hypotheses.

- [ROADMAP.md](ROADMAP.md): the ordered work list, with a feasibility tier for every part of the paper.
- [verification/STATUS.md](verification/STATUS.md): every theorem with its axioms (written by CI).
- Work goes through the roadmap one item at a time. An item is pushed to `main` and ticked only after CI passes.

## What is and is not verified

| Paper result | Status in Lean | Lean statements |
|---|---|---|
| `m_N`, `μ` closed forms (§3 scalar case, §6 first sentence); `m_N = rN − μ` for large `N` | **Proved** | `jetMult_scalar`, `le_jetMult`, `jetMult_missingProfile`, `profileMu_missingProfile` (`DegreeProfile.lean`); `jetMult_eq_of_le`, `jetMult_eventually_eq`, `jetMult_missingProfile_eq` (`DegreeProfileLarge.lean`) |
| Region of Theorem E from the criterion `m_q > p` of Theorem D | **Proved** (arithmetic only) | `lt_jetMult_missing_iff` (`AreaArithmetic.lean`) |
| `q − p > 1` ⟺ `p/q ≠ 1 − 1/N` (Theorem A at `n = 1` vs. the Lyubarskii–Nes / Faulhuber–Petersen form) | **Proved** (arithmetic only) | `one_lt_sub_iff_forall_ne` (`AreaArithmetic.lean`) |
| Lemma 3.1, counting step: `∑ e − N(N−1)/2 ≥ m_N` for index sets avoiding the profile | **Proved**, with sharpness (the combinatorial step; the Wronskian part is E4 below) | `jetMult_le_sum_sub` (`JetCount.lean`); `jetMult_sharp` (`JetCountSharp.lean`) |
| Lemma 3.1, common-jet multiplicity: `r` relations at `ζ` with highest orders `d₀ < ⋯ < d_{r−1}` force the Wronskian of `N` entire functions to vanish to order `≥ m_N` at `ζ` | **Proved** for entire functions, with no independence hypothesis (E4) | `lemma31_order`, `lemma31` (`JetMultiplicity.lean`) |
| Degree profile of `𝒰_r = span{h₀,…,h_{r−2},h_r}` is `0,…,r−2,r` (§6) | **Proved** (probabilists' Hermite polynomials) | `degreeSet_missingHermiteSpan` (`Windows.lean`) |
| Dimension counts in the proofs of Theorems C and E (§5–6), including `E_r = −1, 2` and the excess of one | **Proved** | `theoremC_counts_even`, `theoremC_counts_odd`, `theoremC_counts_k_zero`, `missingParitySum_eq`, `theoremE_excess_*` (`ParityCounts.lean`) |
| Reflection traces of §5: on `σ`-twisted `m`-periodic sequences (dimension `m`), `c ↦ c(−·)` has trace `t_m(σ)` and `y_j ↦ y_{−j−1}` has trace `t̃_m(σ)`; their `η`-eigenspaces have dimension `(m + η t)/2` | **Proved** | `finrank_twisted`, `trace_twistedRefl`, `trace_twistedHalfRefl`, `finrank_eigenspace_twistedRefl`, `finrank_eigenspace_twistedHalfRefl` (`ReflectionTrace.lean`) |
| Lemma 5.1 for `m = 1` and for square pencils (`k = 1`, the degree-2 and 3 construction) | **Proved** | `column_family_degenerate`, `square_pencil_singular` (`PencilObstruction.lean`) |
| Lemma 5.1, general case | **Proved** (Nullstellensatz and a bigraded dimension count instead of Chern classes) | `rectangularPencilObstruction`, `lemma51` (`PencilObstructionGeneral.lean`) |
| Gaussian identities of §3: square completion; `D^j e^{−βz²} = P_j e^{−βz²}` with `deg P_j = j`, leading coefficient `(−2β)^j` | **Proved** | `norm_exp_gauss_shift` (`Gaussian.lean`); `gaussDerivPoly_natDegree_leadingCoeff`, `iteratedDeriv_gauss` (`GaussianDerivative.lean`) |
| §7 brackets for `λ_±`, `det B₀ > 0`, discriminant `> 0` | **Proved**, no named hypothesis | `s7LambdaMinus_mem`, `s7LambdaPlus_mem`, `det_s7B0_pos`, `s7_disc_pos` (`IntervalCertificate.lean`) |
| §7: `g_−` is strictly positive, and neither `g_±` generates a frame at area 3/5 | **Proved, conditional** on `BoundedKernelCriterion` (positivity needs no hypothesis) | `s7_positive_not_frame`, `s7_not_frame` (`Section7.lean`) |
| Gabor frames, polynomial–Gaussian windows, `V_n(c)` | Defined | `IsFrame`, `Lattice`, `polyGauss`, `V` (`Gabor.lean`, `Windows.lean`) |
| Lemma 2.1 (bounded-kernel criterion), metaplectic covariance, density necessity | Named hypotheses, not proved | `BoundedKernelCriterion`, `MetaplecticCovariance`, `DensityNecessity` (`Inputs.lean`) |
| Theorem C (parity-refined endpoint sharpness), all lattices, degree exactly `n` | **Proved, conditional** on `BoundedKernelCriterion` and `MetaplecticCovariance` | `theoremC_exact_of_inputs` (`TheoremA.lean`); `theoremC'`, `theoremC_exact'` (`PencilObstructionGeneral.lean`) |
| Absolute convergence of `∑ₖ aₖ P(y − k/β) e^{−c(y−k/β)²}` for bounded `(aₖ)` | **Proved** | `polyGauss_shift_isBigO`, `summable_polyGauss_shift` (`GaussSum.lean`) |
| The Gaussian series `F(z) = ∑ₖ cₖ e^{−β(z−k)²}` of §3 (bounded `c`, `ℜβ > 0`): entire, `\|F^{(j)}(t+is)\| ≤ C_j(1+\|s\|)^j e^{γs²}`, `F(z + τ) = e^{π²/β − 2πiz} F(z)` with `τ = iπ/β`, and `F ≢ 0` when `c ≠ 0` | **Proved** | `differentiable_gaussianSeries`, `norm_gaussianSeries_le` (`GaussianSeries.lean`); `gaussianSeries_add_tau`, `gaussianSeries_sub_add_tau` (`GaussianSeriesQuasi.lean`); `norm_iteratedDeriv_gaussianSeries_le` (`GaussianSeriesDeriv.lean`); `integral_gaussianSeries_on_line`, `exists_gaussianSeries_ne_zero` (`GaussianSeriesNonzero.lean`) |
| Wronskians `Wr(f₀, …, f_{N−1}) = det [D^i f_j]` of entire functions: translation, constant factors, the common-factor rule `Wr(g f₀, …) = g^N Wr(f₀, …)`; for `W_N = Wr(F(· − jα))`, the quasi-periodicity `W_N(z + τ) = e^{Nπ²/β − 2πiNz + πiαN(N−1)} W_N(z)` and `\|W_N(t+is)\| ≤ C_N(1+\|s\|)^{N(N−1)/2} e^{Nγs²}` (§3) | **Proved** | `wronskian_mul_left`, `wronskian_comp_add_const`, `wronskian_const_mul` (`Wronskian.lean`); `gaussWronskian_add_tau`, `norm_gaussWronskian_le` (`WronskianGaussian.lean`) |
| `W_N ≢ 0`: the translates `F(· − jα)` are eigenvectors of the twisted translation by `τ` with eigenvalues `e^{2πijα}`, hence linearly independent when these are distinct (irrational `α`, or `α = p/q` with `N ≤ q`); holomorphic functions on a connected open set with vanishing Wronskian are linearly dependent there (§3) | **Proved** | `linearIndependent_gaussTranslates`, `injective_exp_of_irrational`, `injective_exp_of_rat` (`GaussTranslatesIndependent.lean`); `exists_dependence_of_wronskian_eq_zero`, `exists_wronskian_ne_zero`, `exists_gaussWronskian_ne_zero` (`WronskianNonzero.lean`) |
| Lemma 3.2, first step: `∑ log(R/‖u − c‖) ≥ πR²/(2A) − K R` over the lattice points `u` within `R` of `c ∉ Γ` | **Proved** (the circle-average bound E6b and the zero count E6c are not) | `sum_log_latticeBall_ge`, `exists_lattice_log_sum` (`LatticeLogSum.lean`) |
| Lemma 2.1 kernel → Gaussian series, and the key inequality `m_N ≤ Nδ` (§3) | **Proved**, no named hypothesis | `exists_relation_of_kernel` (`KernelToSeries.lean`); `key_inequality` (`KeyInequality.lean`) |
| Lemma 3.2 (oblique zero count) | **Proved** | `oblique_zero_count` (`ObliqueZeroCount.lean`) |
| Theorem A (sharp universal criterion for `V_n(c)`), all lattices | **Proved, conditional** on `BoundedKernelCriterion`, `MetaplecticCovariance`, `DensityNecessity` | `theoremA` (`TheoremA.lean`) |
| Theorem D (multiwindow degree-profile criterion), all lattices | **Proved, conditional** on `BoundedKernelCriterion`, `MetaplecticCovariance` | `theoremD` (`TheoremD.lean`) |
| Theorem E (missing-Hermite frame set), all lattices | **Proved, conditional** on `BoundedKernelCriterion`, `MetaplecticCovariance`, `DensityNecessity`; windows `He_n(κt)e^{−ct²}` | `theoremE` (`TheoremE.lean`) |
| Theorem B (Chern classes) | Not planned (roadmap G1) | none |

All frame statements are conditional: they assume Lemma 2.1 and, where listed, metaplectic covariance and the
density theorem, which are stated as named hypotheses and not proved. Theorem B is not proved.

## Build

```sh
lake exe cache get
lake build
python3 axiom_audit.py
```
