import FramesAudit.Gabor
import FramesAudit.Windows

/-!
# A3. Named analytic inputs

Roadmap item A3. The analytic results that the paper takes from the literature, stated as
`Prop`-valued definitions. They are **not** proved here and nothing in this library assumes them
silently: a theorem that uses one takes it as an explicit hypothesis. No theorem in this file.

* `BoundedKernelCriterion`: Lemma 2.1 of the paper ([1, Prop. 2.1], resting on
  Gröchenig–Romero–Stöckler [5, Thms 2.1, 6.1] and [6]). On a rectangular lattice `αℤ × βℤ`, a
  finite family of polynomial–Gaussian windows with a common exponent `c`, `ℜc > 0`, not all zero,
  is a frame if and only if, for every `x ∈ ℝ`, the only bounded sequence `(a_k)` with
  `∑_k a_k gᵢ(x + αj − k/β) = 0` for all `j ∈ ℤ` and all windows `i` is zero. The sampling form
  follows [1, Prop. 2.1]; a theorem that uses this hypothesis must be checked against that source's
  sign and normalization conventions, which this file does not certify.
* `MetaplecticCovariance`: §2 of the paper. For every lattice `Λ` and every exponent `c` with
  `ℜc > 0` there are `α, β > 0` with `αβ = area Λ`, an exponent `c'` with `ℜc' > 0`, and a linear
  bijection `T` of `ℂ[X]` preserving every degree and parity, such that a family `(Pᵢ e^{−ct²})` is a
  frame over `Λ` exactly when `((T Pᵢ) e^{−c't²})` is a frame over `αℤ × βℤ`.
* `DensityNecessity`: classical density results. A frame of `r` polynomial–Gaussian windows over `Λ`
  has `area Λ ≤ r`; a single polynomial–Gaussian window (a Schwartz function) is never a frame at
  area one (Balian–Low).

What this file does NOT contain: any proof of these statements. Mathlib has none of the required
theory (Wiener amalgam spaces, the Gröchenig–Romero–Stöckler sampling theorems, the metaplectic
representation, density theorems for Gabor frames).
-/

namespace Frames

/-- A bounded sequence `a` that annihilates every window of the family at `x` (the equations of
Lemma 2.1 on `αℤ × βℤ`). -/
def IsBoundedKernel {ι : Type} (c : ℂ) (Ps : ι → Polynomial ℂ) (α β x : ℝ) (a : ℤ → ℂ) : Prop :=
  (∃ M : ℝ, ∀ k, ‖a k‖ ≤ M) ∧
    ∀ (i : ι) (j : ℤ), ∑' k : ℤ, a k * polyGauss c (Ps i) (x + α * j - k / β) = 0

/-- Lemma 2.1 of the paper, as a named hypothesis. -/
def BoundedKernelCriterion : Prop :=
  ∀ (ι : Type) [Fintype ι] (c : ℂ), 0 < c.re → ∀ Ps : ι → Polynomial ℂ, (∃ i, Ps i ≠ 0) →
    ∀ (α β : ℝ) (hα : 0 < α) (hβ : 0 < β),
      IsFrame (fun i => polyGauss c (Ps i)) (Lattice.rect α β hα.ne' hβ.ne') ↔
        ∀ (x : ℝ) (a : ℤ → ℂ), IsBoundedKernel c Ps α β x a → a = 0

/-- A linear bijection of `ℂ[X]` that preserves degrees and parities. -/
def IsDegreeParityPreserving (T : Polynomial ℂ ≃ₗ[ℂ] Polynomial ℂ) : Prop :=
  (∀ P, (T P).natDegree = P.natDegree) ∧
    (∀ P, P.comp (-Polynomial.X) = P → (T P).comp (-Polynomial.X) = T P) ∧
    (∀ P, P.comp (-Polynomial.X) = -P → (T P).comp (-Polynomial.X) = -T P)

/-- Metaplectic covariance (§2 of the paper), as a named hypothesis. -/
def MetaplecticCovariance : Prop :=
  ∀ (Λ : Lattice) (c : ℂ), 0 < c.re →
    ∃ (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (c' : ℂ) (T : Polynomial ℂ ≃ₗ[ℂ] Polynomial ℂ),
      α * β = Λ.area ∧ 0 < c'.re ∧ IsDegreeParityPreserving T ∧
      ∀ (ι : Type) [Fintype ι] (Ps : ι → Polynomial ℂ),
        IsFrame (fun i => polyGauss c (Ps i)) Λ ↔
          IsFrame (fun i => polyGauss c' (T (Ps i))) (Lattice.rect α β hα.ne' hβ.ne')

/-- Density necessity and the Balian–Low exclusion at area one, as a named hypothesis. -/
def DensityNecessity : Prop :=
  (∀ (ι : Type) [Fintype ι] (c : ℂ), 0 < c.re → ∀ (Ps : ι → Polynomial ℂ) (Λ : Lattice),
    IsFrame (fun i => polyGauss c (Ps i)) Λ → Λ.area ≤ Fintype.card ι) ∧
  (∀ (c : ℂ), 0 < c.re → ∀ (P : Polynomial ℂ) (Λ : Lattice),
    IsFrame (fun _ : Unit => polyGauss c P) Λ → Λ.area ≠ 1)

end Frames
