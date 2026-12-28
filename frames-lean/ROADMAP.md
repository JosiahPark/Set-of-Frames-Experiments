# Roadmap: Lean companion to "Sharp universal frame criteria and missing-Hermite multiwindow systems"

Paper: Checkpoint 3, 4 Nov 2026, [`../frame-sets-checkpoint-03.pdf`](../frame-sets-checkpoint-03.pdf). It proves
a sharp universal frame criterion for polynomial–Gaussian windows `P(t)e^{−ct²}` (`ℜc > 0`) on every lattice
(Theorem A), a Chern-class bound on spaces of frame generators (Theorem B), parity-refined endpoint
counterexamples (Theorem C), a multiwindow degree-profile criterion (Theorem D), and the exact frame set of the
missing-Hermite family `h₀, …, h_{r−2}, h_r` (Theorem E). A summary and the comparison with Faulhuber–Petersen
are in [`../frame-sets-results.md`](../frame-sets-results.md).

This project follows the conventions of the stealth project
([JosiahPark/stealth-non-lattice](https://github.com/JosiahPark/stealth-non-lattice), `stealth-lean/`).
Items are worked through in order. Each item names its file. An item is ticked (`- [x]`) in the same commit that
adds its file, and only after `lake build` and `axiom_audit.py` pass with the pinned toolchain (Lean 4.35.0 +
Mathlib v4.35.0). `- [-]` marks an item that is skipped or split. CI (`.github/workflows/lean.yml` at the
repository root) builds `frames-lean/` and runs `axiom_audit.py` on every push.
[`verification/STATUS.md`](verification/STATUS.md) lists every theorem with its axioms; CI rewrites it on `main`.
[docs/roadmap.svg](docs/roadmap.svg) is a picture of this file and [docs/roadmap.html](docs/roadmap.html) an interactive
map of it. After every build CI redraws both (`tools/build_roadmap.py`, using the layout data in
`docs/roadmap_config.json`: short labels, item dependencies, and which items feed which result of the paper). The
external copy of the map is the [claude.ai artifact](https://claude.ai/artifact/66UjTACFWPVFs3n5aobyG8), written by `tools/artifact_page.py`.

Rules: no `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `native_decide`, `implemented_by`, `extern` or heartbeat
options. Each file starts with a `/-! ... -/` docstring saying what it proves and what it does NOT prove.
**A statement of the paper that is not proved in Lean may enter only as an explicit, named hypothesis**, such as a
`structure` field or a `Prop`-valued definition passed as an argument. Nothing here may be described as a proof of
a theorem of the paper unless it has no such hypothesis and this file says which clauses it covers.

Status 2026-12-28: 409 of 409 theorems verified with standard axioms only (local build with the pinned toolchain).
Sections A–F are done. **Theorems A, C, D and E are proved conditionally** on three named analytic inputs that are
not proved: `BoundedKernelCriterion` (Lemma 2.1), `MetaplecticCovariance` (§2) and, for the necessity directions,
`DensityNecessity` (density theorem and Balian–Low). Every other step of the paper's argument for these four
theorems is checked in Lean, with Lemma 5.1 and Lemma 3.2 proved, and so is the §7 example (from Lemma 2.1). Theorem B (Chern classes) is not planned (G1);
no item is open.

## Feasibility summary

The paper uses tools at three very different distances from current Mathlib.

| Tier | What | Plan |
|---|---|---|
| 1. Provable now | Degree-profile arithmetic (`m_N`, `μ`), area arithmetic, the combinatorial core of Lemma 3.1, parity/trace dimension counts (§5–6), square-pencil and `m = 1` cases of Lemma 5.1, Gaussian identities | Sections B, C, D1–D2, E1 (all done) |
| 2. Provable with substantial work | Done: the general Lemma 5.1 (D3); the Gaussian series `F` (E2); Wronskians and `W_N ≢ 0` (E3, E5); Lemma 3.1 (E4); Lemma 3.2 (E6); the passage from the bounded kernel to `F` and the key inequality (F1a–F1b) | Sections D3, E2–E6, F1a–F1b |
| 3. Out of reach of current Mathlib | The Gröchenig–Romero–Stöckler sampling theorems behind Lemma 2.1, metaplectic covariance, density theorems for Gabor frames, Chern classes of vector bundles over `ℂPⁿ × 𝕋²` (Theorem B) | Named hypotheses (A3), or not planned (G) |

So the realistic end state is like Theorem 1.3 in the stealth project: Theorems A (sufficiency), C, D and E proved
**modulo named analytic inputs**. Those inputs are the bounded-kernel criterion (Lemma 2.1), metaplectic
covariance and the density theorem; the general Lemma 5.1 is proved (D3). Every combinatorial, algebraic and
complex-analytic step of the paper's own argument would be checked in between. Theorem B is not planned.

## A. Definitions and named analytic inputs

- [x] A1. Gabor systems. Define `tfShift (x ω : ℝ) (g : ℝ → ℂ) : ℝ → ℂ := fun t ↦ exp(2πiωt) g(t − x)`; a
  lattice as `A : Matrix (Fin 2) (Fin 2) ℝ` with `det A ≠ 0`, area `|det A|`; and
  `IsFrame (G : ι → (ℝ → ℂ)) (Λ)` by the frame inequality for all `f` in `L²(ℝ)`
  (`MeasureTheory.MemLp f 2`), with `⟨f, π(λ)g⟩ = ∫ f · conj(π(λ)g)` and the sum a `tsum` over `Λ × ι`.
  Unfolding lemmas only. File `FramesAudit/Gabor.lean`.
  - Done 2026-12-09 (CI run 48346794200: 40 of 40 theorems, standard axioms only): definitions `tfShift`, `l2Inner`, `Lattice` (`area`, `point`, `rect`), `IsFrame`; lemmas `Lattice.area_pos`, `Lattice.rect_area`, `isFrame_iff`, `tfShift_apply`.
- [x] A2. Polynomial–Gaussian windows. `polyGauss (P : Polynomial ℂ) (c : ℂ) : ℝ → ℂ`; the space `V_n(c)` as
  a `Submodule`; the echelon-degree profile of a finite-dimensional space of polynomials (the degrees where
  `dim (W ⊓ degreeLE k)` increases) and its agreement with `missingProfile` for `span{h₀,…,h_{r−2},h_r}`.
  Hermite functions via `Polynomial.hermite`. File `FramesAudit/Windows.lean`.
  - Done 2026-12-09 (CI run 48346794200: 40 of 40 theorems, standard axioms only): `polyGauss`, `polyGaussLin`, `V`, `degreeSet`, `hermiteC`, `missingHermiteSpan`; lemmas `polyGauss_mem_V`, `natDegree_hermiteC`, `hermiteC_ne_zero`, `missingProfile_injective`, `missingProfile_mem_degreeSet`, `degreeSet_missingHermiteSpan`. The echelon profile is defined as the set of degrees of nonzero members; Hermite polynomials are the probabilists' `Polynomial.hermite`.
- [x] A3. Named analytic inputs, as `Prop`-valued definitions to be passed as hypotheses, each with a docstring
  citing its source: `BoundedKernelCriterion` (Lemma 2.1 / [1, Prop. 2.1] / [5, Thms 2.1, 6.1]);
  `MetaplecticCovariance` (§2: frame property, degree filtration and parity transfer from rectangular to
  arbitrary lattices of the same area); `DensityNecessity` (no frame at area `> r` for `r` windows, and the
  area-one exclusion). No theorem here. File `FramesAudit/Inputs.lean`.
  - Done 2026-12-09 (CI run 48346794200: 40 of 40 theorems, standard axioms only): `IsBoundedKernel`, `BoundedKernelCriterion`, `IsDegreeParityPreserving`, `MetaplecticCovariance`, `DensityNecessity` (definitions only; the exact sampling form of Lemma 2.1 must be checked against [1, Prop. 2.1] when it is used).

## B. Degree-profile and area arithmetic

- [x] B1. Closed forms of `m_N` and `μ`: the scalar case `m_N = max{0, N − n}`; `m_N ≥ rN − μ`; for the
  missing-Hermite profile `0, …, r−2, r`, `m_N = rN − 1` (`N ≥ 1`) and `μ = 1`.
  File `FramesAudit/DegreeProfile.lean`.
  - Done 2026-12-08 (CI run 48149950557: 9 of 9 theorems, standard axioms only): `jetMult_scalar`, `le_jetMult`, `jetMult_missingProfile`,
    `profileMu_missingProfile`.
- [x] B2. Area arithmetic: `m_q > p ⟺ p/q < r ∧ p/q ≠ r − 1/q` for the missing-Hermite profile (Theorem D ⇒
  region of Theorem E); for coprime `0 < p < q`, `q − p > 1 ⟺ p/q ≠ 1 − 1/N` for all `N ≥ 2` (Theorem A with
  `n = 1` ⟺ the Lyubarskii–Nes form of the `h₁` answer). File `FramesAudit/AreaArithmetic.lean`.
  - Done 2026-12-08 (CI run 48149950557: 9 of 9 theorems, standard axioms only): `lt_jetMult_missing_iff`, `one_lt_sub_iff_forall_ne`.
- [-] B3. Combinatorial core of Lemma 3.1 (split into B3a, B3b).
- [x] B3a. Lower bound: for strictly increasing `d` and a finite `E ⊆ ℕ` avoiding every `d s`,
  `∑_{e ∈ E} e − N(N−1)/2 ≥ jetMult d N` with `N = |E|`. This is the inequality Lemma 3.1 uses.
  File `FramesAudit/JetCount.lean`.
  - Done 2026-12-09 (CI run 48346794200: 40 of 40 theorems, standard axioms only): `sum_card_filter_lt`, `card_filter_lt_add_card_gap`, `jetMult_le_sum_sub`.
- [x] B3b. Sharpness (optional, not used later): the bound is attained by the first `N` elements of `ℕ \ D`.
  File `FramesAudit/JetCountSharp.lean`.
  - Done 2026-12-14 (CI run 49183638022: 46 of 46 theorems, standard axioms only): `card_filter_lt_mem_profile`, `sum_eq_jetMult_of_initial`, `exists_initialAvoiding`, `jetMult_sharp`.
- [x] B4. Large-`N` form: `m_N = rN − μ` once `N ≥ d_s − s` for every `s` (used for irrational areas in the
  proof of Theorem D), and `m_N = rN − μ` for all `N ≥ 1` when the profile is `0, …, r−2, r`.
  File `FramesAudit/DegreeProfileLarge.lean`.
  - Done 2026-12-09 (CI run 48346794200: 40 of 40 theorems, standard axioms only): `jetMult_eq_of_le`, `jetMult_eventually_eq`, `jetMult_missingProfile_eq`.

## C. Parity and dimension counts (§5–§6)

- [x] C1. Twisted periodic sequences. For `σ ∈ {1, −1}` and `m ≥ 1`, the space of `c : ℤ → ℂ` with
  `c (k + m) = σ c k` has dimension `m`; reflection `c ↦ c(−·)` is an involution on it with trace
  `t_m(σ) = 1` (`m` odd), `1 + σ` (`m` even); its `η`-eigenspace has dimension `(m + η t_m(σ))/2`.
  File `FramesAudit/ReflectionTrace.lean`.
  - Done 2026-12-14 (CI run 49184245820: 71 of 71 theorems, standard axioms only): `twisted` (definition), `finrank_twisted`, `trace_twistedRefl`, `finrank_eigenspace_twistedRefl`, with the general involution count `two_mul_finrank_eigenspace`.
- [x] C2. Half-period reflection `y_j ↦ y_{−j−1}`: trace `t̃_m(σ) = σ` (`m` odd), `0` (`m` even), and the
  eigenspace dimensions. File `FramesAudit/ReflectionTrace.lean`.
  - Done 2026-12-14 (CI run 49184245820: 71 of 71 theorems, standard axioms only): `twistedHalfRefl` (definition), `trace_twistedHalfRefl`, `finrank_eigenspace_twistedHalfRefl`. The definitions `reflTrace`, `halfReflTrace`, `eigDim` used in C3–C4 are now proved to be these traces and eigenspace dimensions.
- [x] C3. Dimension counts in the proof of Theorem C: with `n = q − p`, for `n = 2k` (`x = α/2`, `σ = −1`,
  `η = 1`) the input and output dimensions are `m = (p+1)/2` and `ℓ = (q−1)/2 = m + k − 1`; for `n = 2k + 1`
  (`x = 0`, `σ = η = 1`) `m = (p + t_p(1))/2`, `ℓ = (q − t_q(1))/2 = m + k − 1`. Pure arithmetic on top of C1–C2.
  File `FramesAudit/ParityCounts.lean`.
  - Done 2026-12-09 (CI run 48346794200: 40 of 40 theorems, standard axioms only): `reflTrace`, `halfReflTrace`, `eigDim` (definitions), `theoremC_counts_even`, `theoremC_counts_odd`, `theoremC_counts_k_zero`. The trace formulas enter as definitions; that they are traces is C1–C2.
- [x] C4. Dimension excess in the proof of Theorem E: the window-parity sum `E_r = −1` (`r` odd), `2` (`r` even)
  for a parity basis of `𝒰_r`; for `p = rq − 1` and the three listed choices of `(x, σ, η)`, and for `δ = r`,
  `dim(input) − dim(permissible outputs) = 1`. File `FramesAudit/ParityCounts.lean`.
  - Done 2026-12-09 (CI run 48346794200: 40 of 40 theorems, standard axioms only): `sum_range_neg_one_pow`, `missingParitySum_eq`, `totalOutDim` (the paper's closed form of the total output dimension), `theoremE_excess_odd`, `theoremE_excess_even_even`, `theoremE_excess_even_odd`, `theoremE_excess_critical_odd`, `theoremE_excess_critical_even`.

## D. The rectangular matrix-space obstruction (Lemma 5.1)

Lemma 5.1: every `(k+1)`-dimensional linear family of `(m+k−1) × m` complex matrices has a rank-deficient member
at a nonzero parameter.

- [x] D1. Case `m = 1`: `k + 1` vectors in `ℂᵏ` are linearly dependent. File `FramesAudit/PencilObstruction.lean`.
  - Done 2026-12-09 (CI run 48346794200: 40 of 40 theorems, standard axioms only): `column_family_degenerate`.
- [x] D2. Case `k = 1` (square pencils, the case behind the "finite construction in degrees two and three"):
  for `m × m` complex `A, B` with `m ≥ 1`, some `(s, t) ≠ 0` has `det (sA + tB) = 0`. If `B` is singular take
  `(0, 1)`; otherwise an eigenvalue `μ` of `B⁻¹A` (algebraic closedness of `ℂ`) gives `(1, −μ)`.
  File `FramesAudit/PencilObstruction.lean`.
  - Done 2026-12-09 (CI run 48346794200: 40 of 40 theorems, standard axioms only): `square_pencil_singular`.
- [x] D3. General case. The paper uses Chern classes, which Mathlib does not have. The proof here is elementary:
  the `n = m + k − 1` rows are bilinear forms of bidegree `(1,1)` in `(t, v) ∈ ℂ^{k+1} × ℂ^m`. If they had no
  common zero with `t ≠ 0, v ≠ 0`, the Nullstellensatz would put a power of every `tⱼvₗ` in the ideal `J` they
  generate, so `J` would contain all of bidegree `(p,p)` for large `p`. But adding one form of bidegree `(1,1)`
  lowers the codimension of `J` in bidegree `(p,p)` by at most the previous codimension in degree `p − 1`, so
  after `n` forms the dimension `≍ p^{m+k−1}` of bidegree `(p,p)` would be bounded by an `n`-fold cumulative
  sum of a function with finite support, `O(p^{n−1})`. File `FramesAudit/PencilObstructionGeneral.lean`.
  - Done 2026-12-14 (CI run 49202285358: 155 of 155 theorems, standard axioms only): `pencil_core` (any `n ≤ k + m − 1`, `n ≥ 1`), `rectangularPencilObstruction`, `lemma51 : Lemma51`, with the steps `comp_mem_span`, `finrank_step`, `codim_step`, `chain`, `iterate_cum_le`, `card_le_finrank`, `XX_mem_radical`, `D_le_span`. Also `theoremC'` and `theoremC_exact'`: Theorem C without the hypothesis `Lemma51`.

## E. The analytic core (§3)

- [-] E1. Gaussian identities (split into E1a, E1b).
- [x] E1a. The square completion `|e^{−β(t+is−k)²}| = e^{γs²} exp[−u(t − k − (v/u)s)²]` with `u = ℜβ`,
  `v = ℑβ`, `γ = |β|²/u`. File `FramesAudit/Gaussian.lean`.
  - Done 2026-12-09 (CI run 48346794200: 40 of 40 theorems, standard axioms only): `gaussGamma`, `norm_exp_gauss_shift`.
- [x] E1b. The leading coefficient `(−2β)^j` of `D^j φ_β / φ_β` (a polynomial of degree `j`).
  File `FramesAudit/GaussianDerivative.lean`.
  - Done 2026-12-09 (CI run 48348637453: 42 of 42 theorems, standard axioms only): `gaussDerivPoly`, `gaussDerivPoly_natDegree_leadingCoeff`, `iteratedDeriv_gauss` (`D^j e^{−βz²} = P_j(z) e^{−βz²}` on `ℂ`, `deg P_j = j`, leading coefficient `(−2β)^j`).
- [-] E2. The Gaussian series `F(z) = ∑ c_k e^{−β(z−k)²}` for bounded `c`: entire (locally uniform
  convergence of all derivatives), the growth bound `|F^{(j)}(t+is)| ≤ C_j(1+|s|)^j e^{γs²}`, the
  quasi-periodicity `F(z + τ) = e^{π²/β − 2πiz} F(z)` with `τ = iπ/β`, and `F ≢ 0` when `c ≠ 0`
  (split into E2a, E2b, E2c, E2d).
- [x] E2a. The series `gaussianSeries β c` for `ℜβ > 0` and bounded `c`: absolute convergence, `F` entire
  (locally uniform convergence), and `|F(t+is)| ≤ C e^{γs²}`. File `FramesAudit/GaussianSeries.lean`.
  - Done 2026-12-14 (CI run 49380413461: 178 of 178 theorems, standard axioms only): `gaussianSeries` (definition), `gaussianSeries_def`, `summable_theta_bound`, `norm_gauss_term_le`, `summable_norm_gaussianSeries_term`, `summable_gaussianSeries_term`, `differentiable_gaussianSeries`, `exp_neg_sq_shift_le`, `summable_exp_neg_sq_shift`, `tsum_exp_neg_sq_shift_le`, `norm_gaussianSeries_le`. The name `gaussSeries` was taken by the real series of `TheoremC.lean`.
- [x] E2b. Quasi-periodicity `F(z + τ) = e^{π²/β − 2πiz} F(z)`, `τ = iπ/β`; translates `F(· − a)` are
  eigenvectors of translation by `τ` over the common multiplier, with eigenvalue `e^{2πia}`; integer
  translation `F_c(z + n) = F_{c(·+n)}(z)`; linearity in `c`. File `FramesAudit/GaussianSeriesQuasi.lean`.
  - Done 2026-12-14 (CI run 49380413461: 178 of 178 theorems, standard axioms only): `gauss_term_add_tau`, `gaussianSeries_add_tau`, `gaussianSeries_sub_add_tau`, `gaussianSeries_add_int`, `gaussianSeries_smul`, `gaussianSeries_add`. The identities need only `β ≠ 0`, not summability.
- [x] E2c. Derivative growth `|F^{(j)}(t+is)| ≤ C_j(1+|s|)^j e^{γs²}`, by the Cauchy estimate on the circle of
  radius `1/(1+|s|)`. File `FramesAudit/GaussianSeriesDeriv.lean`.
  - Done 2026-12-14 (CI run 49380413461: 178 of 178 theorems, standard axioms only): `gaussGamma_nonneg`, `norm_iteratedDeriv_gaussianSeries_le`.
- [x] E2d. `F ≢ 0` when `c ≠ 0`, by the paper's Fourier argument on the line `z = iθ/(2β)`.
  File `FramesAudit/GaussianSeriesNonzero.lean`.
  - Done 2026-12-14 (CI run 49380413461: 178 of 178 theorems, standard axioms only): `integral_exp_int_mul_I`, `gaussianSeries_on_line`, `integral_gaussianSeries_on_line` (coefficient recovery `2π c_j e^{−βj²}`), `eq_zero_of_gaussianSeries_line_eq_zero` (vanishing on that line already forces `c = 0`), `exists_gaussianSeries_ne_zero`.
- [-] E3. Wronskians of analytic functions: definition (determinant of derivatives), the common-factor rule,
  and the quasi-periodicity and growth of `W_N = Wr(F(· − jα))`. Mathlib only has `Polynomial.wronskian`.
  File `FramesAudit/Wronskian.lean` (split into E3a, E3b).
- [x] E3a. The Wronskian `det [D^i f_j]` of `N` functions `ℂ → ℂ`; translation, constant column factors, and
  the common-factor rule `Wr(g f₀, …, g f_{N−1}) = g^N Wr(f₀, …, f_{N−1})` for entire `g`, `f_j`.
  File `FramesAudit/Wronskian.lean`.
  - Done 2026-12-14 (CI run 49381612032: 188 of 188 theorems, standard axioms only): `wronskian` (definition), `wronskian_def`, `wronskian_comp_add_const`, `wronskian_const_mul`, `sum_range_eq_sum_fin_ite`, `wronskian_mul_left` (Leibniz rule: the matrix of `g f_j` is a lower triangular matrix with diagonal `g` times the matrix of the `f_j`).
- [x] E3b. For `F_j = F(· − jα)` (`α` real) and `W_N = Wr(F₀, …, F_{N−1})`: the quasi-periodicity
  `W_N(z + τ) = e^{Nπ²/β − 2πiNz + πiαN(N−1)} W_N(z)` and the growth bound
  `|W_N(t + is)| ≤ C_N (1 + |s|)^{N(N−1)/2} e^{Nγs²}`. File `FramesAudit/WronskianGaussian.lean`.
  - Done 2026-12-14 (CI run 49381612032: 188 of 188 theorems, standard axioms only): `gaussTranslates`, `gaussWronskian` (definitions), `differentiable_gaussTranslates`, `sum_fin_cast_mul_two`, `sum_fin_val`, `gaussWronskian_add_tau`, `norm_gaussWronskian_le`.
- [x] E4. Lemma 3.1 (common-jet multiplicity), analytic part: under `r` differential relations with distinct
  highest orders at `ζ`, the Wronskian of `N` analytic functions vanishes to order `≥ m_N`, via the
  rank-increase indices and B3a. The paper's proof: rank-increase indices of the jet rows, then Taylor
  elimination, then the counting step B3a (split into E4a, E4b, E4c).
- [x] E4a. The order of a Wronskian. For `f_j` analytic at `ζ` with `analyticOrderAt (f j) ζ ≥ e_j`, the entry
  `D^i f_j` has order `≥ e_j − i` (Mathlib's `AnalyticAt.analyticOrderAt_deriv_add_one`), so every term of the
  determinant, and hence `wronskian f`, has order `≥ ∑ e_j − N(N−1)/2` at `ζ`. Also the column rule
  `Wr(f · A) = det A · Wr(f)` for a constant matrix `A` (`g_j = ∑_k A_{kj} f_k`), which extends
  `wronskian_const_mul`. File `FramesAudit/WronskianOrder.lean`.
  - Done 2026-12-14 (CI run 49419762527: 231 of 231 theorems, standard axioms only): `VanishesTo` with `.mono`, `.mul`, `.add`, `.const_mul`, `.sum`, `.prod`, `vanishesTo_const`, `vanishesTo_zero`, `iteratedDeriv_iteratedDeriv_eq`, `vanishesTo_iteratedDeriv`, `wronskian_vanishesTo`, `wronskian_comb`, `differentiable_comb`, `iteratedDeriv_comb`. Proved for entire `f_j`, in `FramesAudit/JetMultiplicity.lean` rather than `WronskianOrder.lean`.
- [x] E4b. Rank-increase indices. For `f_j` analytic at `ζ`, let `R_i = (D^i f_j(ζ))_j ∈ ℂ^N` be the jet rows and
  `E` the set of `i` with `R_i ∉ span{R_0, …, R_{i−1}}`. Then `|E| ≤ N`; an index `d` with `R_d` in the span of
  the earlier rows is not in `E`; and some invertible `A` (column echelon form of the jet matrix) makes
  `g = f · A` satisfy `analyticOrderAt (g j) ζ ≥ e_j` for the elements `e_1 < … < e_{|E|}` of `E`, while the other
  `g_j` have zero jet at `ζ` and so vanish near `ζ`. File `FramesAudit/JetRank.lean`.
  - Done 2026-12-14 (CI run 49419762527: 231 of 231 theorems, standard axioms only): `jetL`, `jetSub` (the filtration `W_k = {c : (∑ c_j f_j)^{(i)}(ζ) = 0, i < k}`), `mem_jetSub`, `jetSub_anti`, `IsJump`, `jetSub_succ_of_not_jump`, `finrank_le_finrank_inf_ker_add_one`, `finrank_le_card_jumps`, `exists_jetSub_eq_bot`, `not_jump_of_relation`. In `FramesAudit/JetMultiplicity.lean` rather than `JetRank.lean`; it uses the jump indices of `W_k` and a leading-term argument for `det A ≠ 0` instead of a column echelon form, and shows at least `N` jumps when the jets are independent.
- [x] E4c. Lemma 3.1. If `Q_s(D) f_j (ζ) = 0` for all `j` and `s`, where `Q_s` has degree `d_s` and a nonzero
  leading coefficient and `d` is strictly increasing, then `analyticOrderAt (wronskian f) ζ ≥ jetMult d N`.
  Each relation puts `R_{d_s}` in the span of the earlier rows, so `E` avoids every `d_s`. If `|E| = N`, E4a and
  B3a (`jetMult_le_sum_sub`) give the bound; if `|E| < N`, the Wronskian vanishes near `ζ` (order `⊤`). No
  linear independence is assumed; that `W_N ≢ 0` is E5. File `FramesAudit/JetMultiplicity.lean`.
  - Done 2026-12-14 (CI run 49419762527: 231 of 231 theorems, standard axioms only): `lemma31_jets`, `eventually_zero_of_iteratedDeriv_eq_zero`, `wronskian_eventually_zero_of_jet_zero`, `lemma31_order` (`analyticOrderAt (wronskian f) ζ ≥ jetMult d N`, no independence hypothesis), `lemma31`. Entire `f_j`; this is Lemma 3.1 of the paper for entire functions.
- [-] E5. Non-vanishing of `W_N`: eigenvectors of the twisted translation with distinct eigenvalues
  `e^{2πijα}` are linearly independent, and the Wronskian of linearly independent analytic functions is not
  identically zero. File `FramesAudit/WronskianNonzero.lean` (split into E5a, E5b).
- [x] E5a. The translates `F_j = F(· − jα)` are eigenvectors of the twisted translation
  `(Tf)(z) = e^{−(π²/β − 2πiz)} f(z + τ)` with eigenvalues `e^{2πijα}`, nonzero by E2d, hence linearly
  independent when these eigenvalues are distinct; they are distinct for irrational `α`, and for
  `α = p/q` in lowest terms when `N ≤ q`. File `FramesAudit/GaussTranslatesIndependent.lean`.
  - Done 2026-12-14 (CI run 49383255320: 202 of 202 theorems, standard axioms only): `twistedTau` (definition), `twistedTau_apply`, `twistedTau_gaussTranslates`, `gaussTranslates_ne_zero`, `linearIndependent_gaussTranslates`, `exists_int_of_exp_eq`, `injective_exp_of_irrational`, `injective_exp_of_rat`.
- [x] E5b. Holomorphic functions on a connected open set whose Wronskian vanishes there satisfy a nontrivial
  linear relation there (induction on `N`: divide by `f₀`, differentiate, identity theorem); hence linearly
  independent entire functions have a Wronskian `≢ 0`, and `W_N ≢ 0` when the `e^{2πijα}` are distinct.
  File `FramesAudit/WronskianNonzero.lean`.
  - Done 2026-12-14 (CI run 49383255320: 202 of 202 theorems, standard axioms only): `wronskian_congr_of_eventuallyEq`, `wronskian_mul_left_of_analyticAt`, `wronskian_cons_one`, `exists_dependence_of_wronskian_eq_zero`, `exists_wronskian_ne_zero`, `exists_gaussWronskian_ne_zero`, `exists_gaussWronskian_ne_zero_of_irrational`.
- [-] E6. Lemma 3.2 (oblique zero count): a nonzero entire `H` with `|H(t+is)| ≤ C(1+|s|)^M e^{Lγs²}` and zeros
  of order `≥ m` on `x + αℤ + τℤ` (`ℑτ = π/γ`) has `m ≤ Lα`. Mathlib v4.35.0 has Jensen's formula,
  `AnalyticOnNhd.circleAverage_log_norm` in `Mathlib/Analysis/Complex/JensenFormula.lean`, with the divisor given
  by `analyticOrderAt`. The proof must bound the circle average of `log ‖H‖`: Jensen's inequality
  `AnalyticOnNhd.sum_divisor_le`, which uses the maximum on the circle, loses a constant factor
  (split into E6a, E6b, E6c).
- [x] E6a. Lattice log-sum. For `α > 0`, `ℑτ > 0`, the lattice `Γ = x + αℤ + τℤ` with cell area `A = α ℑτ`, and
  `c ∉ Γ`: `∑_{u ∈ Γ, ‖u − c‖ ≤ R} log(R/‖u − c‖) ≥ πR²/(2A) − K(1 + R)` with `K` depending only on `α` and `τ`.
  Compare with `∫ log⁺(R/(‖w − c‖ + diam P)) dw` over the plane tiled by the translates of the half-open cell
  `P` (Mathlib's `ZSpan.fundamentalDomain`, `ZSpan.isAddFundamentalDomain`), and use the radial integral
  `2π∫₀^R ρ log(R/ρ) dρ = πR²/2`. File `FramesAudit/LatticeLogSum.lean`.
  - Done 2026-12-28 (local `lake build` and `axiom_audit.py`: 277 of 277 theorems, standard axioms only): `sum_log_latticeBall_ge` (with the explicit error `(2π(α + ‖τ‖)/A) R`), `exists_lattice_log_sum`, `card_latticeBall_ge`, `finite_latticeIdx`, `latticePt_injective`. The proof differs from the plan above: it writes `log(R/d) = ∫_d^R dt/t` and integrates a lower bound for the point count, so no polar integral is needed.
- [x] E6b. Circle average of the growth bound. If `‖H(t+is)‖ ≤ C(1+|s|)^M e^{Lγs²}` everywhere with `C ≥ 1`, then
  `circleAverage (log ‖H ·‖) c R ≤ LγR²/2 + K'(1 + log(1 + R))` with `K'` depending on `C, M, L, γ, c`: the
  average of `(ℑc + R sin θ)²` over the circle is `(ℑc)² + R²/2`. File `FramesAudit/CircleAverageBound.lean`.
  - Done 2026-12-28 (local `lake build` and `axiom_audit.py`, pinned toolchain): `circleAverage_im_sq`, `circleAverage_log_norm_le` (error `K (1 + log(1 + R))` with `K = log C + M(1 + log(1 + |ℑc|)) + Lγ(ℑc)²`).
- [x] E6c. Lemma 3.2. Choose `c` with `H c ≠ 0` (so `c ∉ Γ`), apply `AnalyticOnNhd.circleAverage_log_norm` on
  `closedBall c R`, drop the nonnegative divisor terms off `Γ`, use order `≥ m` on `Γ` with E6a and E6b, divide by
  `R²` and let `R → ∞`: `mγ/(2α) ≤ Lγ/2`, since `A = απ/γ`. File `FramesAudit/ObliqueZeroCount.lean`.
  - Done 2026-12-28 (local `lake build` and `axiom_audit.py`, pinned toolchain): `oblique_zero_count` (Lemma 3.2), `sum_le_finsum_divisor`. No named hypothesis. It assumes `γ > 0` and `L ≥ 0`.

## F. Assembly (conditional on Section A3)

- [x] F1a. From a bounded kernel to the Gaussian series (§3, first paragraph). Let `IsBoundedKernel c Ps α β x a`
  hold with `a ≠ 0`, and put `b = c/β²` (`ℜb > 0`), `F = gaussianSeries b a` and `δ = αβ`. Then there are
  polynomials `Q_i` with `Q_i(D) e^{−bz²} = Ps_i(z/β) e^{−bz²}` and `deg Q_i = deg Ps_i` (by E1b, `Q ↦ Q(D)φ_b/φ_b`
  is a degree-preserving linear bijection of `ℂ[X]`) such that `Q_i(D)F(βx + jδ) = 0` for all `i` and `j ∈ ℤ`
  (termwise differentiation of the series). The span of the `Q_i` has the same degree set as the span of the
  `Ps_i`, so it has a basis with strictly increasing degrees `d_1 < … < d_r`, whose members satisfy the same
  relations. File `FramesAudit/KernelToSeries.lean`.
  - Done 2026-12-28 (local `lake build` and `axiom_audit.py`, pinned toolchain: 305 of 305 theorems, standard axioms only): `exists_relation_of_kernel`, `hasSum_iteratedDeriv_gaussianSeries`, `gaussOp_surj`. No named hypothesis. It gives one `Q` for each degree in the span, which replaces the basis argument above.
- [x] F1b. The key inequality (§3, proof of Theorem D), with no named hypothesis. Let `F = gaussianSeries b a` with
  `ℜb > 0` and `a ≠ 0` bounded, and let `Q_s(D)F(x + jδ) = 0` for all `j ∈ ℤ` and `s`, with `deg Q_s = d_s`
  strictly increasing. Then `jetMult d N ≤ Nδ` for every `N` such that the numbers `e^{2πijδ}`, `0 ≤ j < N`,
  are distinct. At each point `x + kδ` all translates `F(· − jδ)` satisfy the relations, so E4c gives
  `W_N` order `≥ m_N` there. The quasi-periodicity of E3b (its multiplier has no zeros) moves these zeros to all of
  `x + δℤ + τℤ`. Then E3b's growth bound (`L = N`), E5b and E6c give `m_N ≤ Nδ`.
  File `FramesAudit/KeyInequality.lean`.
  - Done 2026-12-28 (local `lake build` and `axiom_audit.py`, pinned toolchain: 305 of 305 theorems, standard axioms only): `key_inequality`. No named hypothesis.
- [x] F1. Theorem D from `BoundedKernelCriterion`, F1a, F1b and B4. On `αℤ × βℤ` with `δ = αβ`: a frame at
  irrational `δ < r` (every `N` is admissible, and by B4 `m_N = rN − μ` for large `N`, so `m_N ≤ Nδ` forces
  `δ ≥ r`), and at `δ = p/q` in lowest terms when `m_q > p` (take `N = q`, admissible by `injective_exp_of_rat`).
  On every lattice given `MetaplecticCovariance`, whose `T` preserves the degree of every polynomial and hence
  the degree set of the span. File `FramesAudit/TheoremD.lean`.
  - Done 2026-12-28 (local `lake build` and `axiom_audit.py`, pinned toolchain: 305 of 305 theorems, standard axioms only), conditional on `BoundedKernelCriterion` and `MetaplecticCovariance`: `theoremD`, `theoremD_rect`.
- [x] F2. Theorem A, sufficiency: the case `r = 1` of F1 with `jetMult_scalar` (`m_q > p ⟺ q − p > n`), on every
  lattice. Also prove `RationalSufficiency` from `BoundedKernelCriterion` and `MetaplecticCovariance`, so that
  `theoremC_exact'` (degree exactly `q − p`) follows from those two inputs alone.
  File `FramesAudit/TheoremA.lean`.
  - Done 2026-12-28 (local `lake build` and `axiom_audit.py`, pinned toolchain: 305 of 305 theorems, standard axioms only), conditional on `BoundedKernelCriterion` and `MetaplecticCovariance`: `theoremA_sufficiency`, `rationalSufficiency`, `theoremC_exact_of_inputs`; `theoremA` (the equivalence) also uses `DensityNecessity`.
- [x] F3a. Gaussian sums with bounded coefficients: for `ℜc > 0`, `x ↦ P(y − x/β) e^{−c(y−x/β)²}` is
  `O(|x|^{−2})`, so `∑ₖ aₖ g(y − k/β)` converges absolutely for bounded `(aₖ)`; linearity and parity of `polyGauss`.
  File `FramesAudit/GaussSum.lean`.
  - Done 2026-12-14 (CI run 49194594005: 108 of 108 theorems, standard axioms only): `poly_gauss_isBigO`, `polyGauss_shift_isBigO`, `summable_polyGauss_shift`, `polyGauss_neg_of_parity`.
- [x] F3. Theorem C from `BoundedKernelCriterion`, C1–C3 and D (D3 or the named hypothesis), with the degree
  being exactly `n` from F2. File `FramesAudit/TheoremC.lean`.
  - Done 2026-12-14 (CI run 49194594005: 108 of 108 theorems, standard axioms only), conditional: `theoremC` gives, on every lattice of reduced area `p/q < 1`, a nonzero `P` of degree `≤ q − p` and parity `(−1)^(q−p)` whose window is not a frame, from `BoundedKernelCriterion`, `MetaplecticCovariance` and Lemma 5.1 as the named hypothesis `Lemma51` (matrix form `RectangularPencilObstruction m k`). `theoremC_exact` adds the degree exactly `q − p` from the named hypothesis `RationalSufficiency` (the rational half of Theorem A's sufficiency, F2), as the paper does. Also `theoremC_rect_even`, `theoremC_rect_odd` (the §5 Bloch argument on `αℤ × βℤ`), `pencil_abstract`, `exists_pencil_kernel` (the case `k = 0` needs no hypothesis), `degParity_symm_parity`. Removing `RationalSufficiency` needs F2. Since D3, `theoremC'` and `theoremC_exact'` (`PencilObstructionGeneral.lean`) no longer assume `Lemma51`.
- [x] F4a. Failure at the excluded areas of Theorem E on rectangular lattices (§6), from `BoundedKernelCriterion`.
  For a parity basis of `𝒰_r` and `δ = r − 1/q` or `δ = r`, the §5 Bloch argument with `r` windows: by C4 the
  input dimension exceeds the total permissible output dimension by one, so some nonzero bounded sequence
  annihilates every window and the system is not a frame. No Lemma 5.1 is needed (a direct kernel, as in
  `exists_pencil_kernel`). This extends the Bloch step of `theoremC_rect_even` and `theoremC_rect_odd`
  (`TheoremC.lean`) from one window to `r`. File `FramesAudit/TheoremEFailure.lean`.
  - Done 2026-12-28 (CI run 52213087104: 263 of 263 theorems, standard axioms only): `theoremE_kernel_penultimate` and `theoremE_kernel_critical` (a nonzero common bounded kernel, no named hypothesis); `theoremE_fails_penultimate`, `theoremE_fails_critical` and the `theoremE_fails_hermite_*` forms from `BoundedKernelCriterion`. Rectangular lattices only; the transfer to other lattices is F4.
- [x] F4. Theorem E: sufficiency from F1 with `degreeSet_missingHermiteSpan` and B2 (`lt_jetMult_missing_iff`),
  failure from F4a, area `> r` from `DensityNecessity`, on every lattice by `MetaplecticCovariance` (it preserves
  degrees and parities), and for any basis of `𝒰_r` (the kernel equations of Lemma 2.1 depend only on the span).
  Its `r = 1` case is the frame set of `h₁` (Faulhuber–Petersen on rectangular lattices).
  File `FramesAudit/TheoremE.lean`.
  - Done 2026-12-28 (local `lake build` and `axiom_audit.py`, pinned toolchain: 305 of 305 theorems, standard axioms only), conditional on `BoundedKernelCriterion`, `MetaplecticCovariance` and `DensityNecessity`: `theoremE`, on every lattice, for the windows `He_n(κt)e^{−ct²}` with `κ ≠ 0`. That the paper's normalized `h_n` are multiples of these at `κ = 2√π`, `c = π` is not proved in Lean.
- [x] F5. Theorem A, necessity, via Theorem C (`theoremC'`: some window of degree `q − p ≤ n` fails) instead of
  Theorem B. Together with `DensityNecessity` for `δ ≥ 1`, this gives the full equivalence of Theorem A without
  topology. Lemma 5.1 is proved (D3), so this item needs only F3 and B2 and does not wait for F1.
  File `FramesAudit/TheoremANecessity.lean`.
  - Done 2026-12-28 (CI run 52213087104: 263 of 263 theorems, standard axioms only), conditional on `BoundedKernelCriterion`, `MetaplecticCovariance` and `DensityNecessity`: `theoremA_necessity`, `theoremA_necessity_V`, `theoremA_necessity_paper`, `theoremA_exists_nonframe`.

## G. Not planned

- [-] G1. Theorem B (dimension bound via Chern classes over `ℂPⁿ × 𝕋²`). Mathlib has no characteristic
  classes of complex vector bundles, no cohomology ring of `ℂPⁿ × 𝕋²`, and no Whitney sum formula. Skipped.
  F5 recovers the part of Theorem B that Theorem A needs.

## H. The explicit example (§7)

- [x] H1. Positivity: if `λ₋ < 0` then `(t² − λ₋)e^{−πt²} > 0` for all real `t`; with the stated bracket for
  `λ₋` as a hypothesis. File `FramesAudit/PositiveExample.lean`.
  - Done 2026-12-09 (CI run 48346794200: 40 of 40 theorems, standard axioms only): `quadGauss_pos`, `quadGauss_pos_of_bracket`.
- [x] H2. The interval certificate in the kernel: bracket the truncated Gaussian sums `S_d` for `|ℓ| ≤ 3`
  with rational bounds on `exp`, the tail bound `< 10^{−220}`, `det B₀ > 0` and the discriminant `> 0`.
  Feasible but costly without `native_decide`. Optional. File `FramesAudit/IntervalCertificate.lean`.
  - Done 2026-12-28 (local `lake build` and `axiom_audit.py`, pinned toolchain: 409 of 409 theorems, standard axioms only): `det_s7B0_pos`, `s7_disc_pos`, `s7LambdaMinus_mem`, `s7LambdaPlus_mem` (the paper's brackets of width 10⁻¹⁵), `s7_det_eq_zero`, with no named hypothesis. `FramesAudit/Section7.lean` then proves that neither window generates a frame at area 3/5 (`s7_not_frame`, `s7_positive_not_frame`), conditional on `BoundedKernelCriterion`.
