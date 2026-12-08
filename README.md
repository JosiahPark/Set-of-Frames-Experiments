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

## License

See [LICENSE](LICENSE).
