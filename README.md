# Set of Frames Experiments

Research drafts on frames: Gabor frame sets of polynomial–Gaussian and Hermite windows, and equiangular tight frames (ETFs).

## Contents

| File | Description |
|---|---|
| [`frame-sets-checkpoint-03.pdf`](frame-sets-checkpoint-03.pdf) | *Sharp universal frame criteria and missing-Hermite multiwindow systems*, Checkpoint 3 (4 Nov 2026) |
| [`frame-sets-results.md`](frame-sets-results.md) | Theorems A–E from Checkpoint 3 and how they compare with Faulhuber–Petersen's frame set of $h_1$ |
| [`frames-lean/`](frames-lean/) | Lean 4 + Mathlib verification of statements from Checkpoint 3, in the style of the stealth project ([roadmap](frames-lean/ROADMAP.md)) |
| [`non-steiner-etf-family.pdf`](non-steiner-etf-family.pdf) | *A candidate recursive family of non-Steiner complex ETFs* (Sep 2026 draft) |

## Gabor frame-set results at a glance

Lattice area is written $\delta$. Windows are $P(t)e^{-ct^2}$ with $\Re c>0$. See [`frame-sets-results.md`](frame-sets-results.md) for the precise statements.

- **Theorem A.** Every nonzero polynomial–Gaussian of degree $\le n$ generates a frame over every lattice of area $\delta$
  exactly when $\delta<1$ and either $\delta$ is irrational or $\delta=p/q$ (reduced) with $q-p>n$.
- **Theorem B.** At area $p/q$, a complex space of frame generators in $M^1$ has dimension at most $q-p$, and this bound is attained.
  The proof is a Chern-class obstruction.
- **Theorem C.** At the endpoint $n=q-p$, some window of degree exactly $n$ and parity $(-1)^n$ fails to be a frame.
- **Theorem D.** A multiwindow sufficiency criterion based on the echelon degrees of the windows.
- **Theorem E.** For the windows $\{h_0,\dots,h_{r-2},h_r\}$, the multiwindow system is a frame exactly when $\delta<r$ and $\delta\ne r-1/q$.
- **Compared with Faulhuber–Petersen** ([arXiv:2609.02610](https://arxiv.org/abs/2609.02610)), which gives the frame set of
  $h_1$ on rectangular lattices: Theorem E with $r=1$ gives the same frame set, $\delta<1$ and $\delta\ne1-1/N$, and
  extends it to all lattices. Theorems A–E also cover higher degrees, complex Gaussian exponents and multiwindow systems.
  The manuscript does **not** determine the frame set of a single $h_n$ for $n\ge2$.

> These are AI-assisted research drafts with written proofs. They have not been peer reviewed.

## Non-Steiner complex ETFs (candidate family)

From [`non-steiner-etf-family.pdf`](non-steiner-etf-family.pdf) (September 2026 research draft; novelty review open).

A concrete candidate construction for a recursive family of non-Steiner complex equiangular tight frames, built from unrestricted block assembly of complex Hadamards and positive-diagonal Hermitian Hadamards. The construction and inequivalence statements have proofs. A targeted literature search did not locate this unrestricted block construction or the resulting parameter families (not exhaustive).

For every $r \ge 1$ it produces a generically non-Steiner family with

$$
N_r = 16 \cdot 4^r,\quad n_r = \sqrt{N_r} = 2^{r+2},\quad d_r = \frac{N_r(N_r-1)}{2},\quad \kappa_r = \frac{r+1}{2} N_r - 8\cdot 2^r + 1.
$$

The first family ($r=1$) consists of 64 equiangular lines in $\mathbb{C}^{28}$ with generic real parameter dimension 49 (after quotienting by unitaries and individual phases). Generic members are not equivalent to any standard Steiner ETF with these parameters, not equivalent to an ordinary tensor product of smaller positive-diagonal Hermitian Hadamards, and genuinely variable.

These numerical parameters $(N,d)$ were already known; the potential novelty is the construction and its non-Steiner deformation families. The non-tensor theorem is proved for the first family (order 64) and is not asserted at every recursive level.

> AI-assisted research draft with written proofs. Not peer reviewed. No priority claim.

## Lean verification

[![Lean roadmap: which results of the paper are proved in Lean, and the status of every work item](frames-lean/docs/roadmap.svg)](frames-lean/ROADMAP.md)
[![Steklov Lean map (build 2026-11-18, 964/964 theorems pass)](steklov-lean-map.png)](steklov-lean-map.png)

**[Interactive map](https://claude.ai/artifact/66UjTACFWPVFs3n5aobyG8)** (external link, claude.ai). Click the picture for the statements of the items.

> **Temporary issue:** Lean 4.37 build error (see issue). The Steklov map above is from an earlier successful build (2026-11-18).

[`frames-lean/`](frames-lean/) is a Lean 4 + Mathlib (v4.35.0) project, `FramesAudit`, that checks statements of
Checkpoint 3. It follows the stealth project's conventions: one file per roadmap item, no `sorry` or escape hatches,
and statements of the paper that are not proved allowed only as named hypotheses.

- **Status:** see [`frames-lean/verification/STATUS.md`](frames-lean/verification/STATUS.md). CI rewrites it after
  every build of `main` ([workflow runs](https://github.com/JosiahPark/Set-of-Frames-Experiments/actions/workflows/lean.yml)).
  On 9 December 2026 it lists 42 of 42 theorems verified with only Lean's standard axioms; 15 of 30 roadmap items
  are done.
- **Proved so far:** the combinatorial, arithmetic and linear-algebra steps of the proofs. These are the closed
  forms of $m_N$ and $\mu$, the counting bound inside Lemma 3.1, the degree profile $0,\dots,r-2,r$ of the
  missing-Hermite span, the parity dimension counts of Theorems C and E, Lemma 5.1 for $m=1$ and for square pencils,
  the Gaussian square completion and the derivative formula $D^j e^{-\beta z^2}=P_j e^{-\beta z^2}$, positivity of the §7 window, the passage from Theorem D's criterion $m_q>p$ to
  Theorem E's region, and the equivalence $q-p>1 \iff p/q\ne 1-1/N$ between Theorem A at $n=1$ and the
  Faulhuber–Petersen form of the $h_1$ answer. Gabor frames and the windows are defined, and the analytic inputs
  (Lemma 2.1, metaplectic covariance, density) are stated as named hypotheses.
  **No frame statement is proved yet.** See the table in [`frames-lean/README.md`](frames-lean/README.md).
- **Plan:** [`frames-lean/ROADMAP.md`](frames-lean/ROADMAP.md) has the ordered work list and a feasibility tier for
  every part of the paper. The target is Theorems A, C, D and E, conditional on named analytic inputs (the
  Gröchenig–Romero–Stöckler kernel criterion, metaplectic covariance and the density theorem). Theorem B (Chern
  classes) is not planned.
- **Progress:** an hourly scheduled task works through the roadmap one item at a time and commits to `main` only
  after CI passes.

## License

See [LICENSE](LICENSE).
