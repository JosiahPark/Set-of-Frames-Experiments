import Mathlib

/-!
# Shared definitions: echelon-degree profiles

Definitions (with unfolding lemmas only) for the arithmetic of §1 and §3 of "Sharp universal frame
criteria and missing-Hermite multiwindow systems" (Checkpoint 3, 4 Nov 2026). Other files in
`FramesAudit/` should `import FramesAudit.Basic` and reuse these definitions.

Conventions.

* An echelon-degree profile of `r` windows is `d : Fin r → ℕ`. The paper indexes it `d₁ < ⋯ < d_r`
  from `1`. Here the index `s : Fin r` starts at `0`, so the paper's `d_{s+1}` is `d s`. The strict
  increase is the separate hypothesis `StrictMono d` wherever it is needed.
* `jetMult d N` is the paper's `m_N = ∑_{s=1}^r max{0, N + s − 1 − d_s}`. With `0`-based `s` the
  summand is `N + s − d s`, and truncated natural subtraction is exactly `max{0, ·}`.
* `profileMu d` is the paper's `μ = ∑ d_s − r(r−1)/2`, written as `∑_s (d s − s)` in `ℤ`. The two
  agree because `∑_{s<r} s = r(r−1)/2`.
* `missingProfile r` is the degree profile `0, 1, …, r − 2, r` of the missing-Hermite span
  `𝒰_r = span{h₀, …, h_{r−2}, h_r}` of Theorem E. For `r = 1` it is the profile `1` of `span{h₁}`.

What this file does NOT contain: Gabor systems, frames, polynomial–Gaussian windows, or any
analytic object. These are roadmap section A. Nothing here is a theorem of the paper.
-/

namespace Frames

open Finset

/-- The paper's `m_N = ∑_{s=1}^r max{0, N + s − 1 − d_s}`, with `0`-based index `s`. -/
def jetMult {r : ℕ} (d : Fin r → ℕ) (N : ℕ) : ℕ :=
  ∑ s : Fin r, (N + (s : ℕ) - d s)

/-- The paper's `μ = ∑_s d_s − r(r−1)/2`, written as `∑_s (d_s − s)` with `0`-based `s`. -/
def profileMu {r : ℕ} (d : Fin r → ℕ) : ℤ :=
  ∑ s : Fin r, ((d s : ℤ) - ((s : ℕ) : ℤ))

/-- The degree profile `0, 1, …, r − 2, r` of `span{h₀, …, h_{r−2}, h_r}`. -/
def missingProfile (r : ℕ) : Fin r → ℕ :=
  fun s => if (s : ℕ) + 1 = r then r else (s : ℕ)

theorem jetMult_def {r : ℕ} (d : Fin r → ℕ) (N : ℕ) :
    jetMult d N = ∑ s : Fin r, (N + (s : ℕ) - d s) := rfl

theorem profileMu_def {r : ℕ} (d : Fin r → ℕ) :
    profileMu d = ∑ s : Fin r, ((d s : ℤ) - ((s : ℕ) : ℤ)) := rfl

theorem missingProfile_apply (r : ℕ) (s : Fin r) :
    missingProfile r s = if (s : ℕ) + 1 = r then r else (s : ℕ) := rfl

end Frames
