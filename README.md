# Set of Frames Experiments

Research drafts on frames: Gabor frame sets of polynomial–Gaussian and Hermite windows, and equiangular tight frames (ETFs).

## Contents

| File | Description |
|---|---|
| [`frame-sets-checkpoint-03.pdf`](frame-sets-checkpoint-03.pdf) | *Sharp universal frame criteria and missing-Hermite multiwindow systems*, Checkpoint 3 (4 Nov 2026) |
| [`frame-sets-results.md`](frame-sets-results.md) | All results of Checkpoint 3: Theorems A–E, the supporting lemmas, the §7 example, worked tables, open questions, and the comparison with Faulhuber–Petersen's frame set of $h_1$ |
| [`frames-lean/`](frames-lean/) | Lean 4 + Mathlib verification of statements from Checkpoint 3, in the style of the stealth project ([roadmap](frames-lean/ROADMAP.md)) |
| [`non-steiner-etf-family.pdf`](non-steiner-etf-family.pdf) | *A candidate recursive family of non-Steiner complex ETFs* (Sep 2026 draft) |

## Reproduce the positive non-frame example

Run `python3 experiments/check_section7.py` from the repository root (Python 3.9+, no packages required).
The [checker](experiments/check_section7.py) refines both §7 root brackets to width $10^{-60}$.

At area $3/5$, Theorem A guarantees a frame for every nonzero window in $V_1(\pi)$.
Theorem B caps the dimension of such a space at two. Adding the quadratic term gives a
three-dimensional space, and §7 exhibits a failing member that is strictly positive everywhere.

The [rectangular extension](frame-sets-results.md#reproducing-the-example-and-varying-the-rectangle)
covers $ab=3/5$ and $1\le\pi/b^2\le5.27$, including the square. Each rectangle admits its own
positive counterexample. This calculation uses interval arithmetic and the scalar kernel criterion.
It is separate from the manuscript and Lean verification.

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

![Theorems A and C: the lowest window degree that fails at each rational lattice area](figures/theorem-a-c.svg)

### More results from Checkpoint 3

- **Theorem A, restated.** The rational areas below one where some window in $V_n(c)$ fails are exactly $1-k/q$ with
  $1\le k\le n$ and $\gcd(k,q)=1$. Degree 1 adds $1/2, 2/3, 3/4,\dots$, degree 2 adds $1/3, 3/5, 5/7,\dots$, and degree 3
  adds $1/4, 2/5, 4/7, 5/8,\dots$
- **Area one.** No scalar window in $M^1$ is a frame at area one (Theorem B with $p=q=1$).
- **Irrational areas.** Below one, every nonzero polynomial multiple of a fixed Gaussian is a frame generator. This space is
  infinite-dimensional, while at rational area $p/q$ the cap is $q-p$, attained by $V_{q-p-1}(c)$.
- **Explicit positive counterexample (§7).** $g_-(t)=(t^2-\lambda_-)e^{-\pi t^2}$ with
  $-0.000859194838060<\lambda_-<-0.000859194838059$ is strictly positive and is **not** a frame on
  $\sqrt{3/5}\,\mathbb{Z}\times\sqrt{3/5}\,\mathbb{Z}$ (area $3/5$). The constant is certified with 75-digit interval
  arithmetic and a tail bound below $10^{-220}$.

  ![The two windows of section 7, which are not frames at area 3/5](figures/section7.svg)

- **Degrees two and three.** At areas with $q-p\in\{2,3\}$, every generalized eigenvalue $z$ of an explicit square
  Gaussian-sum pencil, $\det(B_n-zB_0)=0$, gives a non-frame window $(t^n-zt^{\varepsilon})e^{-\beta t^2}$.
- **Key lemmas.** Lemma 3.1: the Wronskian of $N$ translates vanishes to order at least $m_N$ (common-jet multiplicity).
  Lemma 3.2: an oblique zero count, $m\le L\alpha$. Lemma 5.1: every $(k+1)$-dimensional linear family of
  $(m+k-1)\times m$ complex matrices has a rank-deficient nonzero member. The Chern number behind Theorem B is
  $c_{n+1}(K)=\binom{q-1}{n}\omega h^n\ne0$.
- **Theorem E for small $r$.** $\{h_0,h_1,h_2,h_4\}$ is a frame exactly for areas below 4 other than $3, 7/2, 11/3, 15/4,\dots$
  In general the system is a frame at every area below $r-1$, and the excluded areas $r-1/q$ accumulate only at $r$.
- **Undecided cases.** For $\{h_0,h_3\}$ or $\{h_1,h_2\}$, Theorem D gives a frame at irrational areas below 2 and at $p/q$ with
  $p\le2q-3$. It leaves $1, 4/3, 3/2, 8/5, 5/3, 7/4,\dots$ open.

The worked tables, every supporting lemma and the list of open questions are in [`frame-sets-results.md`](frame-sets-results.md).

> These are AI-assisted research drafts with written proofs. They have not been peer reviewed.

## Non-Steiner complex ETFs (candidate family)

From [`non-steiner-etf-family.pdf`](non-steiner-etf-family.pdf) (September 2026 research draft; novelty review open).

A concrete candidate construction for a recursive family of non-Steiner complex equiangular tight frames, built from unrestricted block assembly of complex Hadamards and positive-diagonal Hermitian Hadamards. The draft reports proofs of construction and inequivalence, but the uploaded excerpt omits them. A targeted literature search did not locate this unrestricted block construction or the resulting parameter families (not exhaustive).

For every $r \ge 1$ it produces a generically non-Steiner family with

$$
N_r = 16 \cdot 4^r,\quad n_r = \sqrt{N_r} = 2^{r+2},\quad d_r = \frac{n_r(n_r-1)}{2},\quad \kappa_r = \frac{r+1}{2} N_r - 8\cdot 2^r + 1.
$$

| $r$ | Lines $N_r$ | Ambient dimension $d_r$ | Family dimension $\kappa_r$ |
|---|---|---|---|
| 1 | 64 | 28 | 49 |
| 2 | 256 | 120 | 353 |
| 3 | 1024 | 496 | 1985 |

The first family ($r=1$) consists of 64 equiangular lines in $\mathbb{C}^{28}$ with generic real parameter dimension 49 (after quotienting by unitaries and individual phases). Generic members are not equivalent to any standard Steiner ETF with these parameters, not equivalent to an ordinary tensor product of smaller positive-diagonal Hermitian Hadamards, and genuinely variable.

These numerical parameters $(N,d)$ were already known: $N=n^2$ lines in dimension $n(n-1)/2$ is the Steiner ETF built from the complete graph $K_n$ (the $2$-$(n,2,1)$ design). The potential novelty is the construction and its non-Steiner deformation families. The non-tensor theorem is proved for the first family (order 64) and is not asserted at every recursive level.

The PDF in this repository currently holds the status page and the start of the statement of Theorem 1 (the four-block construction). The rest of Theorem 1, its proof, the inequivalence and non-tensor results, the parameter count and the recursion are not yet in the file.

> AI-assisted research draft with written proofs. Not peer reviewed. No priority claim.

## Lean verification

[![Lean roadmap: which results of the paper are proved in Lean, and the status of every work item](frames-lean/docs/roadmap.svg)](frames-lean/ROADMAP.md)

**[Interactive map](https://claude.ai/artifact/66UjTACFWPVFs3n5aobyG8)** (external link, claude.ai). Click the picture for the statements of the items.

[`frames-lean/`](frames-lean/) is a Lean 4 + Mathlib (v4.35.0) project, `FramesAudit`, that checks statements of
Checkpoint 3. It follows the stealth project's conventions: one file per roadmap item, no `sorry` or escape hatches,
and statements of the paper that are not proved allowed only as named hypotheses.

- **Status:** see [`frames-lean/verification/STATUS.md`](frames-lean/verification/STATUS.md). CI rewrites it after
  every build of `main` ([workflow runs](https://github.com/JosiahPark/Set-of-Frames-Experiments/actions/workflows/lean.yml)).
  On 28 December 2026 it lists 409 of 409 theorems verified with only Lean's standard axioms; all 49 planned
  roadmap items are done. Theorem B is not formalized.
- **Proved so far:** the combinatorial, arithmetic and linear-algebra steps of the proofs. These are the closed
  forms of $m_N$ and $\mu$, the counting bound inside Lemma 3.1 and its sharpness, the degree profile $0,\dots,r-2,r$ of the
  missing-Hermite span, the parity dimension counts of Theorems C and E together with the reflection traces they rest on, Lemma 5.1 in general (by the Nullstellensatz and a dimension count, in place of the paper's Chern classes),
  the Gaussian square completion and the derivative formula $D^j e^{-\beta z^2}=P_j e^{-\beta z^2}$, the Gaussian series
  $F(z)=\sum_k c_k e^{-\beta(z-k)^2}$ of §3 (entire, $|F^{(j)}(t+is)|\le C_j(1+|s|)^j e^{\gamma s^2}$, quasi-periodic under
  $\tau=i\pi/\beta$, and $F\not\equiv0$ when $c\ne0$), Wronskians of entire functions with the common-factor rule, Lemma 3.1 (the Wronskian vanishes to order at least $m_N$ at a common jet; entire functions), the
  quasi-periodicity and growth of the Wronskian $W_N$ of the translates $F(\cdot-j\alpha)$, and $W_N\not\equiv0$ when the
  numbers $e^{2\pi ij\alpha}$ are distinct (the translates are independent, and independent analytic functions have a
  Wronskian $\not\equiv0$), the §7 root brackets and the positivity of its window, the passage from Theorem D's criterion $m_q>p$ to
  Theorem E's region, and the equivalence $q-p>1 \iff p/q\ne 1-1/N$ between Theorem A at $n=1$ and the
  Faulhuber–Petersen form of the $h_1$ answer. Also proved: the passage from a bounded kernel to the Gaussian series, the key inequality $m_N\le N\delta$, and
  Lemma 3.2 (the oblique zero count). Gabor frames and the windows are defined, and the analytic inputs
  (Lemma 2.1, metaplectic covariance, density) are stated as named hypotheses.
  **Theorems A, C, D and E are proved conditionally**, on every lattice: they assume Lemma 2.1 and metaplectic
  covariance, and A and E also the density theorem, as named hypotheses that are not proved. The §7 example (no frame at area 3/5) is
  proved from Lemma 2.1 alone. Theorem B is not proved.
  See the table in [`frames-lean/README.md`](frames-lean/README.md).
- **Plan:** [`frames-lean/ROADMAP.md`](frames-lean/ROADMAP.md) has the ordered work list and a feasibility tier for
  every part of the paper. The target is Theorems A, C, D and E, conditional on named analytic inputs (the
  Gröchenig–Romero–Stöckler kernel criterion, metaplectic covariance and the density theorem). Theorem B (Chern
  classes) is not part of it.
- **Progress:** work goes through the roadmap one item at a time, and an item is ticked only after its build and axiom audit pass.

## License

See [LICENSE](LICENSE).
