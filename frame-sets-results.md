# Frame-set results (Checkpoint 3) and comparison with Faulhuber–Petersen

Source: [`frame-sets-checkpoint-03.pdf`](frame-sets-checkpoint-03.pdf), *Sharp universal frame criteria and
missing-Hermite multiwindow systems*, Checkpoint 3, 4 November 2026.

> **Status.** This is an AI-assisted working manuscript with written proofs. It has **not** been peer reviewed.
> An in-session AI audit found no fatal gap in Theorems A–E, but no human expert has checked them yet.
> The literature comparison was targeted, not exhaustive, and no priority is claimed.

**On this page:** [Setting](#setting) · [Main theorems](#main-theorems) · [Index of results](#index-of-results) ·
[Further consequences](#further-consequences-stated-in-the-manuscript) · [Supporting lemmas](#supporting-lemmas-and-identities) ·
[The explicit example](#the-explicit-example-7) · [Worked tables](#worked-tables) ·
[Comparison with Faulhuber–Petersen](#comparison-with-faulhuberpetersen) · [Open questions](#open-questions)

## Setting

- Time–frequency shifts: $\pi(x,\omega)f(t) = e^{2\pi i \omega t} f(t-x)$.
- A full-rank lattice $\Lambda = A\mathbb{Z}^2$ has area $\delta = |\det A|$. Area $\delta$ is the reciprocal of the density.
- $\mathcal{G}(g,\Lambda) = \{\pi(\lambda)g\}_{\lambda\in\Lambda}$. With several windows, the system is a frame for scalar
  $L^2(\mathbb{R})$, not a vector-valued superframe.
- Polynomial–Gaussian windows:
  $V_n(c) = \{P(t)e^{-ct^2} : P\in\mathbb{C}[t],\ \deg P\le n\}$, with $\Re c > 0$, so **complex** Gaussian exponents are allowed.
- $h_j$ denotes the normalized Hermite functions, with $h_0(t) = 2^{1/4}e^{-\pi t^2}$.
- $M^1(\mathbb{R})$ is the Feichtinger algebra. All spaces $V_n(c)$ consist of Schwartz functions and lie in $M^1$.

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

The echelon-degree profile is the list of degrees at which the dimension of the span's intersection with
$\{\deg\le k\}$ goes up. It does not depend on the chosen basis.

**Theorem E (exact missing-Hermite family).** Let $\mathcal{U}_r=\operatorname{span}\{h_0,\dots,h_{r-2},h_r\}$ (all Hermite
functions up to $h_r$ except $h_{r-1}$), and let $\mathcal{U}_1=\operatorname{span}\{h_1\}$. For any basis of $\mathcal{U}_r$
and any full-rank lattice, the multiwindow system is a frame **exactly** when

$$0<\delta<r,\qquad \delta\notin\Bigl\{\,r-\tfrac1q : q\in\mathbb{N},\ r-\tfrac1q>0\Bigr\}.$$

Examples:
- $\{h_0,h_2\}$: all areas below 2 except $1, 3/2, 5/3, 7/4,\dots$
- $\{h_0,h_1,h_3\}$: all areas below 3 except $2, 5/2, 8/3, 11/4,\dots$

**Explicit example (§7).** A strictly positive quadratic–Gaussian window that is **not** a frame at area $3/5$. This is
endpoint sharpness with numerator $p=3>1$. The coefficients come from an explicit Gaussian-sum pencil and are certified
with 75-digit directed interval arithmetic and a proved tail bound. Full details are [below](#the-explicit-example-7).

## Index of results

Every numbered result of the manuscript, where it is proved, and its status in the Lean project
[`frames-lean/`](frames-lean/) as of 28 December 2026 ([current status](frames-lean/verification/STATUS.md)).

| Result | Section | What it says | Lean |
|---|---|---|---|
| Theorem A | §1; proof §3–4 | Sharp universal criterion for $V_n(c)$ | Proved from Lemma 2.1, metaplectic covariance and the density theorem |
| Theorem B | §4 | At most $q-p$ dimensions of frame generators | Not formalized (Chern classes) |
| Theorem C | §5 | Endpoint failure in exact degree $n$, parity $(-1)^n$ | Proved from Lemma 2.1 and metaplectic covariance |
| Theorem D | §3 | Multiwindow sufficiency via $m_q>p$ | Proved from Lemma 2.1 and metaplectic covariance |
| Theorem E | §6 | Exact frame set of $\{h_0,\dots,h_{r-2},h_r\}$ | Proved from Lemma 2.1, metaplectic covariance and the density theorem, for windows $He_n(\kappa t)e^{-ct^2}$ |
| Lemma 2.1 | §2 | Common-kernel criterion | Named hypothesis, not proved |
| Lemma 3.1 | §3 | Wronskian vanishes to order $\ge m_N$ | Proved |
| Lemma 3.2 | §3 | Oblique zero count, $m\le L\alpha$ | Proved |
| Lemma 5.1 | §5 | Rank-deficient member of a matrix family | Proved |
| Degree 2–3 construction | §5 | Non-frame windows from generalized eigenvalues | Square-pencil case proved |
| §7 example | §7 | Positive non-frame window at area $3/5$ | Proved from Lemma 2.1; the brackets and positivity need no hypothesis |

![What each Lean result assumes](figures/assumptions.svg)

"Proved from" means the statement is checked in Lean assuming the listed results, which are stated in Lean as named
hypotheses and not proved.

## Further consequences stated in the manuscript

1. **Area one.** Theorem B with $p=q=1$ shows that no scalar window in $M^1$ generates a frame over a lattice of area one.
   This is the critical-density obstruction for $M^1$ windows, recovered here by the topological argument.
2. **Irrational areas: no dimension cap.** At every irrational area below one, the space of all polynomial multiples of a
   fixed Gaussian, $\bigcup_n V_n(c)$, is infinite-dimensional and every nonzero member generates a frame. The manuscript does
   not claim that this space is closed, or that one lower frame bound works for all degrees. Compare Theorem B: at
   rational area $p/q$ the cap is $q-p$.
3. **The cap is attained.** For $p<q$, the space $V_{q-p-1}(c)$ has dimension $q-p$ and all its nonzero members are frame
   generators (Theorem A). So Theorem B's bound is an equality.
4. **Scalar case of Theorem D.** For one window of degree $n$, $m_q=\max\{0,\,q-n\}$, and $m_q>p$ becomes $q-p>n$. This is
   the sufficient half of Theorem A.
5. **Two independent routes to endpoint failure.** The necessity in Theorem A follows from Theorem B (topology). Theorem C
   gives a second route through reflection traces and Lemma 5.1, and it also controls the parity of the failing window.
6. **Why the degree in Theorem C is exact.** A failing window of degree below $n=q-p$ is impossible, because Theorem A
   already makes every window of degree $<q-p$ a frame.
7. **Finite construction in degrees two and three.** When $n=q-p\in\{2,3\}$, the restricted Bloch matrices are square. Let
   $B_0$ be the matrix for $t^{\varepsilon}e^{-\beta t^2}$ and $B_n$ the matrix for $t^ne^{-\beta t^2}$, with
   $\varepsilon=n\bmod 2$. The lower-degree window is a frame, so $B_0$ is invertible. Every generalized eigenvalue $z$ with
   $\det(B_n-zB_0)=0$ gives a non-frame window $(t^n-zt^{\varepsilon})e^{-\beta t^2}$. The §7 example is an instance with $n=2$.
8. **The two ingredients of Theorem E are separate.** Theorem D gives sufficiency. Failure at the listed areas comes from a
   parity–dimension count that applies to any family with the same parity counts. The missing-Hermite family is where the
   two conditions meet.

## Supporting lemmas and identities

### Pre-Gramian criterion (§2)

**Bounded-kernel criterion** ([1, Prop. 2.1], based on [6]). For a rectangular lattice $a\mathbb{Z}\times b\mathbb{Z}$ and a
scalar window $g\in M^1$, the Gabor system fails to be a frame if and only if there are $x\in\mathbb{R}$ and a nonzero
bounded sequence $c\in\ell^\infty(\mathbb{Z})$ with

$$\sum_{k\in\mathbb{Z}} c_k\, g\bigl(x+aj-k/b\bigr)=0\qquad\text{for all } j\in\mathbb{Z}.$$

Square-summable sequences are not enough. The kernel must be allowed to be merely bounded.

**Lemma 2.1 (common-kernel criterion).** For finitely many polynomial–Gaussian windows, not all zero, with a common exponent
of positive real part, the rectangular-lattice multiwindow system is a frame if and only if, for every $x$, the only bounded
sequence solving the equations above for all windows at once is zero. The proof checks stable integer shifts and then
applies Gröchenig–Romero–Stöckler [5, Thms 2.1 and 6.1].

**Covariance.** The Fourier transform, real dilation, and multiplication by a quadratic chirp all preserve the class
$P(t)e^{-ct^2}$ with $\Re c>0$. They also preserve the degree of $P$, every echelon-degree profile, and parity. If
$\Lambda=A\mathbb{Z}^2$ has area $\delta$, then $S=\sqrt{\delta}\,A^{-1}$ is symplectic and maps $\Lambda$ to
$\sqrt{\delta}\,\mathbb{Z}^2$. So every statement proved on rectangular lattices transfers to all full-rank lattices of the
same area.

### Oblique Gaussian periods and Wronskians (§3)

After dilation the lattice parameters are $(\alpha,1)$ and the windows are $Q_s(D)\phi_\beta$, with $\phi_\beta(z)=e^{-\beta z^2}$
and $\Re\beta>0$. The leading coefficient of $D^j\phi_\beta/\phi_\beta$ is $(-2\beta)^j$. A common bounded kernel gives a nonzero
entire function

$$F(z)=\sum_{k\in\mathbb{Z}}c_k e^{-\beta(z-k)^2},\qquad Q_s(D)F(x+j\alpha)=0\quad(s=1,\dots,r;\ j\in\mathbb{Z}).$$

With $u=\Re\beta$, $v=\Im\beta$, $\gamma=|\beta|^2/u$ and $\tau=i\pi/\beta$ (so $\Im\tau=\pi/\gamma$):

- square completion: $\bigl|e^{-\beta(t+is-k)^2}\bigr| = e^{\gamma s^2}\exp\bigl[-u\bigl(t-k-\tfrac{v}{u}s\bigr)^2\bigr]$;
- growth: $|F^{(j)}(t+is)|\le C_j(1+|s|)^j e^{\gamma s^2}$;
- quasi-periodicity: $F(z+\tau)=e^{\pi^2/\beta-2\pi iz}F(z)$.

The Wronskian $W_N=\operatorname{Wr}(F_0,\dots,F_{N-1})$ of the translates $F_j(z)=F(z-j\alpha)$ satisfies

$$W_N(z+\tau)=e^{N\pi^2/\beta-2\pi iNz+\pi i\alpha N(N-1)}W_N(z),\qquad |W_N(t+is)|\le C_N(1+|s|)^{N(N-1)/2}e^{N\gamma s^2}.$$

It is not identically zero when the numbers $e^{2\pi ij\alpha}$, $0\le j<N$, are distinct.

**Lemma 3.1 (common-jet multiplicity).** Suppose $N$ linearly independent functions, analytic near $\zeta$, satisfy $r$
differential relations at $\zeta$ with distinct highest orders $d_1<\dots<d_r$ and nonzero highest coefficients. Then their
Wronskian vanishes to order at least $m_N$ at $\zeta$. The bound is locally sharp: take monomials whose exponents are the first
$N$ nonnegative integers outside $\{d_1,\dots,d_r\}$.

**Lemma 3.2 (oblique zero count).** Suppose a nonzero entire function $H$ satisfies $|H(t+is)|\le C(1+|s|)^Me^{L\gamma s^2}$ and
vanishes to order at least $m\ge1$ at every point of $x+\alpha\mathbb{Z}+\tau\mathbb{Z}$, where $\Im\tau=\pi/\gamma$. Then $m\le L\alpha$.

**Key inequality.** Combining the two lemmas: if the system fails at area $\alpha$, then $m_N\le N\alpha$ for every $N$ such that
the numbers $e^{2\pi ij\alpha}$, $0\le j<N$, are distinct. For irrational $\alpha$ this holds for every $N$, and $m_N=rN-\mu$ for
large $N$, so failure needs $\alpha\ge r$. For $\alpha=p/q$, taking $N=q$ gives $m_q\le p$. This is Theorem D.

### The torus-bundle obstruction (§4)

At area $\alpha=p/q$, with $\sigma=e^{2\pi i\theta}$ and $g\in M^1$, set

$$[A_g(x,\theta)]_{j,k}=\sum_{\ell\in\mathbb{Z}}\sigma^\ell\,g(x+j\alpha-k-\ell p),\qquad 0\le j<q,\ 0\le k<p.$$

- A frame window makes the $q\times p$ matrix $A_g(x,\theta)$ injective at every point.
- $A_g(x+\alpha,\theta)=R(\theta)A_g(x,\theta)$, where $R(\theta)(z_0,\dots,z_{q-1})=(z_1,\dots,z_{q-1},\sigma z_0)$ and
  $\det R(\theta)=(-1)^{q-1}e^{2\pi i\theta}$. So $A_g$ maps the trivial rank-$p$ bundle into a rank-$q$ bundle $E$ over the
  torus, and $\omega=c_1(E)$ generates $H^2(\mathbb{T}^2;\mathbb{Z})$ up to sign.
- If an $(n+1)$-dimensional space of frame generators existed, with $n=q-p$, the quotient bundle $K$ over
  $\mathbb{CP}^n\times\mathbb{T}^2$ would have rank $n$ and total Chern class $c(K)=(1+\omega)/(1-h)^p$. Its top-degree part is

$$c_{n+1}(K)=\binom{q-1}{n}\,\omega h^n\neq 0,$$

  which is impossible for a bundle of rank $n$. For example, at area $3/5$ the coefficient is $\binom{4}{2}=6$.

### Parity counts (§5–6)

For $\sigma\in\{1,-1\}$, sequences with $c_{k+m}=\sigma c_k$ form an $m$-dimensional space. Reflection $c_k\mapsto c_{-k}$ has trace
$t_m(\sigma)=1$ for $m$ odd and $1+\sigma$ for $m$ even, so its $\eta$-eigenspace has dimension $(m+\eta\,t_m(\sigma))/2$. At the
half-period $x=\alpha/2$ the reflection is $y_j\mapsto y_{-j-1}$, with trace $\tilde t_m(\sigma)=\sigma$ for $m$ odd and $0$ for $m$ even.

**Lemma 5.1 (rectangular matrix-space obstruction).** If $m\ge1$ and $k\ge1$, every linear family of $(m+k-1)\times m$ complex
matrices parametrized by a vector space of dimension $k+1$ has a rank-deficient member at a nonzero parameter.

**Dimension counts in Theorem C.** With $n=q-p$:
- if $n=2k$ (so $p,q$ are odd), take $x=\alpha/2$, $\sigma=-1$, $\eta=1$. The input dimension is $m=(p+1)/2$ and the output
  dimension is $\ell=(q-1)/2=m+k-1$;
- if $n=2k+1$, take $x=0$, $\sigma=\eta=1$. Then $m=(p+t_p(1))/2$ and $\ell=(q-t_q(1))/2=m+k-1$. For $k=0$ there are fewer outputs
  than inputs, so a kernel exists directly.

The polynomials of degree at most $n$ and parity $(-1)^n$ form a space of dimension $k+1$, so Lemma 5.1 applies.

**Dimension excess in Theorem E.** For a parity basis of $\mathcal{U}_r$, the window parities add up to $E_r=-1$ if $r$ is odd and
$E_r=2$ if $r$ is even. At $p=rq-1$, and also at $\delta=r$, the stated choices of $(x,\sigma,\eta)$ give
$\dim(\text{input})-\dim(\text{permissible outputs})=1$. This forces a common nonzero bounded kernel.

## The explicit example (§7)

![The two windows of section 7](figures/section7.svg)

Set $\alpha=3/5$, $\beta=5\pi/3$, $x=3/10$, and for $d=0,2$

$$S_d(u)=\sum_{\ell\in\mathbb{Z}}(-1)^\ell(u-3\ell)^d e^{-\beta(u-3\ell)^2},\qquad
B_d=\begin{pmatrix}S_d(3/10) & S_d(-7/10)-S_d(-17/10)\\ S_d(9/10) & S_d(-1/10)-S_d(-11/10)\end{pmatrix}.$$

These are the parity reductions of §5 (inputs with $c_2=-c_1$; outputs with $y_4=-y_0$, $y_3=-y_1$, $y_2=0$). Here $n=q-p=2$,
and the counts of Theorem C give a square $2\times2$ pencil. Let $T=B_0^{-1}B_2$ and

$$\lambda_\pm=\frac{\operatorname{tr}T\pm\sqrt{(\operatorname{tr}T)^2-4\det T}}{2\alpha}.$$

Then $\det(B_2-\alpha\lambda_\pm B_0)=0$, with certified brackets

$$-0.000859194838060<\lambda_-<-0.000859194838059,\qquad 0.160014137929954<\lambda_+<0.160014137929955.$$

Undoing the dilation, neither of

$$g_\pm(t)=(t^2-\lambda_\pm)e^{-\pi t^2}\quad\text{on}\quad a=b=\sqrt{3/5}$$

generates a frame. Since $\lambda_-<0$, the window $g_-$ is **strictly positive** on $\mathbb{R}$. (This is ordinary positivity,
not total positivity.)

**Certificate.** The sums are evaluated for $-3\le\ell\le3$ in 75-digit directed interval arithmetic. All arguments satisfy
$|u|\le17/10$, and $\beta>5$. For $|\ell|\ge4$ the terms decrease with ratio at most $2e^{-354}<1/2$, so every entry's tail,
including a difference of two sums, is below $8(12+17/10)^2e^{-5(12-17/10)^2}<10^{-220}$. The enclosures give
$\det B_0\approx0.5901702995080481$ and discriminant $\approx0.00931688251051974$, both strictly positive. The counterexample
coefficients are the exact values $\lambda_\pm$. Rounding them to decimals is not claimed to preserve frame failure.

### Reproducing the example and varying the rectangle

**Computational extension to §7.** Fix $ab=3/5$ with $a,b>0$. For each rectangle with
$1\le\beta=\pi/b^2\le5.27$, the calculation below gives a strictly positive window
$(t^2-\lambda)e^{-\pi t^2}$ that fails on $a\mathbb Z\times b\mathbb Z$.
The coefficient depends on the rectangle. This is an additional computer-assisted argument,
outside Checkpoint 3 and the Lean audit. The endpoints are convenient bounds for this check.
We do not claim they are sharp.

Run [the checker](experiments/check_section7.py) from the repository root with Python 3.9 or later.
It uses only the standard library.

~~~sh
python3 experiments/check_section7.py
~~~

**Why the two rows suffice.** Keep $x=3/10$ in scaled coordinates and use $x/b$ in the
[bounded-kernel criterion](#pre-gramian-criterion-2). Put $u_j=x+3j/5$. Then

$b^2g(x/b+aj-k/b)=((u_j-k)^2-b^2\lambda)e^{-\beta(u_j-k)^2}.$

Take $(c_0,c_1,c_2)=(v,w,-w)$ and extend by $c_{k+3}=-c_k$. This sequence is bounded and even.
Write $y_j$ for the sum of the right side against $c_k$. Grouping by residues modulo three gives

$\binom{y_0}{y_1}=(B_2-b^2\lambda B_0)\binom{v}{w},$

using the matrices above with the new $\beta$. Since $u_{j+5}=u_j+3$ and $u_{4-j}=3-u_j$,
evenness and the sign change give $y_{j+5}=-y_j$ and $y_{4-j}=-y_j$. Thus $y_2=0$ and
the first two equations imply all the others. A singular pencil supplies a nonzero $(v,w)$.

**What the checker establishes.** It covers the full parameter interval by seven closed subintervals.
On each it encloses both determinants and checks $\det B_0>0>\det B_2$.
Consequently $\det(B_2-zB_0)$ is a real quadratic with positive leading coefficient and negative
constant term. Its roots have opposite signs. Take the negative root $z_-$ and set
$\lambda=z_-/b^2$. This gives strict positivity everywhere and the kernel above proves failure
under the scalar criterion. For the square, $b^2=3/5$, the checker also tests opposite signs at
both pairs of published endpoints and refines each bracket to width $10^{-60}$.

**Error control.** The script uses 260 decimal places of fixed-point interval arithmetic with
outward rounding. It bounds $\pi$ by Machin's formula and alternating arctangent sums, and
bounds exponentials by alternating Taylor sums after division of the argument by $4096$,
followed by twelve squarings. To cover smaller $\beta$ it retains $|\ell|\le8$. For
$j=|\ell|\ge9$ each summand is bounded by

$M_j=(3j+1.7)^2 e^{-(3j-1.7)^2},\qquad M_{j+1}/M_j\le2e^{-160}<1/2.$

Both tails together cost at most $4M_9$ per sum, hence at most $8M_9<10^{-220}$ per matrix entry.

## Worked tables

These tables substitute small values into Theorems A, D and E. They are not separate claims of the manuscript. Every entry
was checked by a short script.

### Theorem A: where some window of degree $\le n$ fails

![Lowest failing degree at each rational area](figures/theorem-a-c.svg)

At a reduced area $p/q<1$, write $k=q-p$. Then $\gcd(k,q)=\gcd(p,q)=1$, so Theorem A can be restated: **the rational areas below
one at which some window in $V_n(c)$ fails are exactly $1-k/q$ with $1\le k\le n$ and $\gcd(k,q)=1$.** All other areas below
one, rational or irrational, admit every nonzero window of degree $\le n$.

| Degree $n$ | Areas added at this degree ($k=n$) | Rule |
|---|---|---|
| 0 | none (the Gaussian is a frame for every $\delta<1$) | none |
| 1 | $1/2,\ 2/3,\ 3/4,\ 4/5,\ 5/6,\dots$ | $1-1/q$ |
| 2 | $1/3,\ 3/5,\ 5/7,\ 7/9,\ 9/11,\dots$ | $1-2/q$, $q$ odd |
| 3 | $1/4,\ 2/5,\ 4/7,\ 5/8,\ 7/10,\ 8/11,\dots$ | $1-3/q$, $3\nmid q$ |

The exceptional set for degree $n$ is the union of the rows $1$ to $n$. At an area in row $n$, Theorem C supplies a failing
window of degree exactly $n$ and parity $(-1)^n$. The §7 example sits at $3/5$ in row 2.

### Theorem E: excluded areas for small $r$

![Frame sets of the missing-Hermite families](figures/theorem-e.svg)

| $r$ | Windows | Start with this range | Remove these areas |
|---|---|---|---|
| 1 | $h_1$ | $0<\delta<1$ | $1/2,\ 2/3,\ 3/4,\ 4/5,\dots$ |
| 2 | $h_0,h_2$ | $0<\delta<2$ | $1,\ 3/2,\ 5/3,\ 7/4,\ 9/5,\dots$ |
| 3 | $h_0,h_1,h_3$ | $0<\delta<3$ | $2,\ 5/2,\ 8/3,\ 11/4,\ 14/5,\dots$ |
| 4 | $h_0,h_1,h_2,h_4$ | $0<\delta<4$ | $3,\ 7/2,\ 11/3,\ 15/4,\ 19/5,\dots$ |

So the system is a frame at every area below $r-1$. Between $r-1$ and $r$ the excluded areas $r-1/q$ accumulate only at $r$.

### Theorem D on other window sets

| Profile | Example windows | $\mu$ | $m_N$ ($N\ge1$) | Theorem D gives a frame at | Sharp? |
|---|---|---|---|---|---|
| $0,1,\dots,r-1$ | $h_0,\dots,h_{r-1}$ | $0$ | $rN$ | every $\delta<r$ | Yes. Agrees with [5, Cor. 6.4] |
| $0,\dots,r-2,r$ | $h_0,\dots,h_{r-2},h_r$ | $1$ | $rN-1$ | $\delta<r$, $\delta\ne r-1/q$ | Yes, by Theorem E |
| $n$ (one window) | $P e^{-ct^2}$, $\deg P=n$ | $n$ | $\max\{0,N-n\}$ | $\delta<1$ irrational or rational with $q-p>n$ | Yes for the class $V_n(c)$, by Theorems A and C |
| $0,3$ | $h_0,h_3$ | $2$ | $N+\max\{0,N-2\}$ | irrational $\delta<2$; $p/q$ with $p\le 2q-3$ | Not decided |
| $1,2$ | $h_1,h_2$ | $2$ | $2N-2$ | irrational $\delta<2$; $p/q$ with $p\le 2q-3$ | Not decided |

For the last two rows, Theorem D leaves the areas $2-1/q$ ($q\ge1$) and $2-2/q$ ($q$ odd, $q\ge3$) open. These are
$1,\ 4/3,\ 3/2,\ 8/5,\ 5/3,\ 7/4,\dots$. The manuscript does not settle them.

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

**What the targeted literature check found.** It located the known $r=1$ results [2, 3], the numerator-one endpoint theorem
[4], and the contiguous multiwindow theorem for $h_0,\dots,h_{r-1}$ [5, Cor. 6.4]. It did not locate the dimension bound of
Theorem B, the parity refinement for arbitrary numerators, or the exact missing-Hermite family for $r\ge2$. Chern-class
obstructions for regular Gabor frames also appear in de Dios Pont–Liehr–Taylor [11], in a different setting: there the
phase space is higher-dimensional, while Theorem B fixes a one-dimensional rational-area lattice and varies the window over a
projective space. None of this establishes priority.

## Open questions

The manuscript lists these as open:

- The exact frame set of a single higher Hermite function $h_n$ with $n\ge2$.
- The frame set of a fixed polynomial–Gaussian window on the remaining rational hyperbolas. Theorems A and C give universal
  sufficiency and the existence of counterexamples, not a window-by-window classification.
- Explicit endpoint windows in general. The construction in Theorem C is algebraic and existential. The explicit
  square-pencil recipe covers degrees two and three only.
- Quantitative lower frame bounds. None are obtained.
- Higher-dimensional phase spaces. These are outside the scope of the manuscript.

The worked table for $\{h_0,h_3\}$ and $\{h_1,h_2\}$ above shows concrete undecided areas.

## Checkpoint history

- **Checkpoint 1.** First analytic, topological and multiwindow arguments.
- **Checkpoint 2.** Precise sampling justification, parity-refined endpoint sharpness, finite constructions, and the positive
  quadratic example.
- **Checkpoint 3** (this file). The completed proof audit, the clarification about common integer translates, stable shifts in
  every $L^s$, $1\le s\le\infty$, outward certificate serialization, and the related topological reference [11].

## References

- [1] J. Lemvig, *On the Gabor frame set of polynomial–Gaussian windows*, [arXiv:2611.05337](https://arxiv.org/abs/2611.05337).
  Real $c$, rectangular lattices, sufficiency $q-p>n$. Checkpoint 3 extends this method.
- [2] M. Faulhuber and P. Petersen, *The frame set of the first Hermite function*, [arXiv:2609.02610](https://arxiv.org/abs/2609.02610).
- [3] L. Liehr, I. Shafkulovska and M. A. Taylor, *Derivatives of theta functions and a problem of Lyubarskii and Nes*,
  [arXiv:2609.27846](https://arxiv.org/abs/2609.27846).
- [4] A. Ulanovskii and I. Zlotnikov, [arXiv:2606.31450](https://arxiv.org/abs/2606.31450). Endpoint sharpness for $p=1$ (Cor. 3.7).
- [5] K. Gröchenig, J. L. Romero and J. Stöckler, *Constr. Approx.* 51 (2020), [arXiv:1712.07899](https://arxiv.org/abs/1712.07899).
  The sampling/frame characterization and the contiguous-Hermite multiwindow theorem.
- [6] K. Gröchenig, J. L. Romero and J. Stöckler, *Invent. Math.* 211 (2018). Sampling theorems for shift-invariant spaces.
- [7] A. Bostan and P. Dumas, *Wronskians and linear independence*, *Amer. Math. Monthly* 117 (2010).
- [8] J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76.
- [11] J. de Dios Pont, L. Liehr and M. A. Taylor, [arXiv:2606.26052](https://arxiv.org/abs/2606.26052). Chern-class
  obstructions for regular Gabor frames in higher dimensions.
