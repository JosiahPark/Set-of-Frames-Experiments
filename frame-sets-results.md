# Frame-set results (Checkpoint 3) and comparison with Faulhuber–Petersen

Source: [`frame-sets-checkpoint-03.pdf`](frame-sets-checkpoint-03.pdf), *Sharp universal frame criteria and
missing-Hermite multiwindow systems*, Checkpoint 3, 4 November 2026.

> **Status.** This is an AI-assisted working manuscript with written proofs. It has **not** been peer reviewed.
> An in-session AI audit found no fatal gap in Theorems A–E, but no human expert has checked them yet.
> The literature comparison was targeted, not exhaustive, and no priority is claimed.

## Setting

- Time–frequency shifts: $\pi(x,\omega)f(t) = e^{2\pi i \omega t} f(t-x)$.
- A full-rank lattice $\Lambda = A\mathbb{Z}^2$ has area $\delta = |\det A|$. Area $\delta$ is the reciprocal of the density.
- $\mathcal{G}(g,\Lambda) = \{\pi(\lambda)g\}_{\lambda\in\Lambda}$. With several windows, the system is a frame for scalar
  $L^2(\mathbb{R})$, not a vector-valued superframe.
- Polynomial–Gaussian windows:
  $V_n(c) = \{P(t)e^{-ct^2} : P\in\mathbb{C}[t],\ \deg P\le n\}$, with $\Re c > 0$, so **complex** Gaussian exponents are allowed.
- $h_j$ denotes the normalized Hermite functions, with $h_0(t) = 2^{1/4}e^{-\pi t^2}$.

## Main theorems

**Theorem A (sharp universal criterion).** Fix $\Re c>0$, $n\ge 0$, and a full-rank lattice $\Lambda$ of area $\delta$.
Every nonzero $g\in V_n(c)$ generates a frame over $\Lambda$ if and only if

$$0<\delta<1 \quad\text{and}\quad \bigl[\ \delta\notin\mathbb{Q}\ \text{ or }\ (\delta=p/q \text{ reduced and } q-p>n)\ \bigr].$$

When $q-p\le n$, the claim is that *some* window in $V_n(c)$ fails, not that every window fails.

**Theorem B (dimension of spaces of frame generators).** Let the lattice have reduced rational area $p/q\le 1$.
Then every complex subspace of $M^1(\mathbb{R})$ of dimension $q-p+1$ contains a nonzero non-frame window.
For $p<q$, the largest subspace whose nonzero members are all frame generators has dimension exactly $q-p$.
The proof is a Chern-class obstruction on a torus bundle.

**Theorem C (parity-refined endpoint sharpness).** Let $\delta=p/q<1$ be reduced and set $n=q-p$. For every $\Re c>0$ and
every lattice of area $\delta$, there is a polynomial $P$ of degree **exactly** $n$ with $P(-t)=(-1)^nP(t)$
such that $\mathcal{G}(Pe^{-ct^2},\Lambda)$ is not a frame.

**Theorem D (multiwindow degree-profile criterion).** Let $g_s=P_se^{-ct^2}$, $s=1,\dots,r$, have a common exponent, and let
the span of the $P_s$ have echelon-degree profile $0\le d_1<\dots<d_r$. Define

$$\mu=\sum_{s=1}^r d_s-\frac{r(r-1)}{2},\qquad m_N=\sum_{s=1}^r\max\{0,\,N+s-1-d_s\}.$$

The multiwindow system is a frame on every lattice of irrational area $\delta<r$. At reduced rational area $\delta=p/q$,
it is a frame if $m_q>p$. In particular, $rq-p>\mu$ is enough.

**Theorem E (exact missing-Hermite family).** Let $\mathcal{U}_r=\operatorname{span}\{h_0,\dots,h_{r-2},h_r\}$ (all Hermite
functions up to $h_r$ except $h_{r-1}$), and let $\mathcal{U}_1=\operatorname{span}\{h_1\}$. For any basis of $\mathcal{U}_r$
and any full-rank lattice, the multiwindow system is a frame **exactly** when

$$0<\delta<r,\qquad \delta\notin\Bigl\{\,r-\tfrac1q : q\in\mathbb{N},\ r-\tfrac1q>0\Bigr\}.$$

Examples:
- $\{h_0,h_2\}$: all areas below 2 except $1, 3/2, 5/3, 7/4,\dots$
- $\{h_0,h_1,h_3\}$: all areas below 3 except $2, 5/2, 8/3, 11/4,\dots$

**Explicit example (§7).** A strictly positive quadratic–Gaussian window that is **not** a frame at area $3/5$. This is
endpoint sharpness with numerator $p=3>1$. The coefficients come from an explicit Gaussian-sum pencil and are certified
with 75-digit directed interval arithmetic and a proved tail bound.

## Comparison with Faulhuber–Petersen

Reference: M. Faulhuber and P. Petersen, *The frame set of the first Hermite function*,
[arXiv:2609.02610](https://arxiv.org/abs/2609.02610) (2026), cited as [2] in the manuscript.

### What Faulhuber–Petersen prove

They determine the frame set of the first Hermite function $h_1$ on **rectangular** lattices $a\mathbb{Z}\times b\mathbb{Z}$,
which proves the Lyubarskii–Nes conjecture. In area form:

$$\mathcal{G}(h_1,a\mathbb{Z}\times b\mathbb{Z}) \text{ is a frame} \iff ab<1 \text{ and } ab\neq 1-\tfrac1N,\ N=2,3,\dots$$

At rational area $p/q$, the condition $ab\ne 1-1/N$ is the same as $q-p\ge 2$. In density form, this matches the rational
result of Liehr–Shafkulovska–Taylor ([arXiv:2609.27846](https://arxiv.org/abs/2609.27846)): density $q/p$ with $q\ge p+2$.

Their method uses the Gröchenig–Romero–Stöckler characterization of semi-regular Gabor frames. This reduces the frame
property to a uniqueness problem for entire functions in a Gaussian shift-invariant space. They then attack that problem
with Wronskians of finitely many translates of a Gaussian shift-invariant function.

### How the Checkpoint 3 results relate

| | Faulhuber–Petersen | Checkpoint 3 manuscript |
|---|---|---|
| Windows | $h_1$, one fixed window | All of $V_n(c)$ for every degree $n$, plus multiwindow families |
| Gaussian exponent | Real ($h_1$) | Any complex $c$ with $\Re c>0$ |
| Lattices | All rectangular lattices, rational and irrational area | All full-rank lattices, via metaplectic covariance |
| Kind of statement | Exact frame set of one window | Universal criterion (A), maximal dimension of frame-generator spaces (B), endpoint counterexamples (C), multiwindow sufficiency (D), exact multiwindow frame sets (E) |
| Sufficiency method | GRS reduction + Wronskians of translates | Same GRS reduction and translated-Wronskian method (via Lemvig's extension), adapted to oblique periods from complex $c$, plus a new common-jet multiplicity lemma for several windows |
| Necessity method | Specific to $h_1$ | Chern-class / torus-bundle obstruction (B), and a separate parity–dimension count (C, E) |
| Certification | Analytic proof, peer-review status not checked here | Written proofs with an in-session AI audit. Not peer reviewed |

**Recovering the $h_1$ result.**
- *Theorem E with $r=1$* gives $\mathcal{U}_1=\operatorname{span}\{h_1\}$ with frame set $0<\delta<1$, $\delta\ne 1-1/q$.
  This is exactly the Faulhuber–Petersen / Lyubarskii–Nes frame set, now on **every** full-rank lattice, not only
  rectangular ones. For rational-area non-rectangular lattices, this was already covered by Liehr–Shafkulovska–Taylor,
  Theorem 1.1. Irrational-area non-rectangular lattices follow here from the complex-exponent case of Theorem A plus
  metaplectic covariance. A metaplectic map sends $h_1$ into $V_1(c')$ with a possibly complex $c'$. We have not checked
  whether this case appears elsewhere in the literature.
- *Sufficiency* is Theorem A with $n=1$: every nonzero window in $V_1(c)$ is a frame when $q-p\ge2$ or $\delta$ is irrational and below 1.
- *Necessity at $\delta=p/(p+1)$*: Theorem C with $n=1$ yields an odd degree-1 polynomial, which means
  $P(t)=\alpha t$ and the window is a multiple of $te^{-ct^2}$. With $c=\pi$, this is $h_1$ itself.
  So the parity refinement shows that $h_1$ is the failing window, not just some degree-1 window.

**What goes beyond Faulhuber–Petersen.**
1. Higher degree. Theorem A gives the sharp threshold $q-p>n$ for the whole class $V_n(c)$. Theorems B and C show this
   threshold cannot be improved, even with parity prescribed.
2. Complex exponents. The Wronskian zero count is done on an oblique lattice of imaginary periods. The cell area and the
   growth estimate change by the same factor.
3. Multiwindow exact frame sets. Theorem E gives exact frame sets for $\{h_0,\dots,h_{r-2},h_r\}$ for every $r$.
   For $r=1$, this is the $h_1$ result. Gröchenig–Romero–Stöckler (Cor. 6.4) covers the contiguous family $\{h_0,\dots,h_{r-1}\}$.
4. A topological obstruction. Theorem B is a dimension bound on spaces of frame generators that holds for all of $M^1$.
   It does not depend on any particular window.

**What the manuscript does not do.** It does not determine the exact scalar frame set of any single higher Hermite
function $h_n$ with $n\ge2$. It also does not determine the frame set of a fixed polynomial–Gaussian on the remaining
rational hyperbolas. Theorems A and C state universal sufficiency and the existence of counterexamples, not a
window-by-window classification. Faulhuber–Petersen's theorem is the window-by-window answer for $n=1$, and the
manuscript's results are consistent with it and extend it in the directions above.

## Other references cited

- J. Lemvig, *On the Gabor frame set of polynomial–Gaussian windows*, [arXiv:2611.05337](https://arxiv.org/abs/2611.05337).
  Real $c$, rectangular lattices, sufficiency $q-p>n$. Checkpoint 3 extends this method.
- A. Ulanovskii and I. Zlotnikov, [arXiv:2606.31450](https://arxiv.org/abs/2606.31450). Endpoint sharpness for $p=1$ (Cor. 3.7).
- K. Gröchenig, J. L. Romero and J. Stöckler, *Constr. Approx.* 51 (2020). The sampling/frame characterization and the
  contiguous-Hermite multiwindow theorem.
- J. de Dios Pont, L. Liehr and M. A. Taylor, [arXiv:2606.26052](https://arxiv.org/abs/2606.26052). Chern-class
  obstructions for regular Gabor frames in higher dimensions. That work uses a different setting than Theorem B.
