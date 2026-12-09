import Mathlib

/-!
# C3. Dimension counts in the proof of Theorem C

Roadmap item C3 (pure arithmetic). §5 of the paper uses two reflections on the `m`-dimensional
space of sequences with `c (k + m) = σ c k`, `σ = ±1`:

* the reflection `c ↦ c(−·)`, with trace `t_m(σ) = 1` (`m` odd) and `1 + σ` (`m` even);
* the half-period reflection `y_j ↦ y_{−j−1}`, with trace `t̃_m(σ) = σ` (`m` odd) and `0`
  (`m` even);

and an involution with trace `t` on an `m`-dimensional space has `η`-eigenspace of dimension
`(m + η t)/2`. Here these are definitions (`reflTrace`, `halfReflTrace`, `eigDim`); that they are
the traces and eigenspace dimensions is roadmap items C1–C2, not proved here.

Proved here, with `n = q − p` and `q = p + n`:

* `theoremC_counts_even`: for `n = 2k` with `p` odd (forced by coprimality), the input dimension
  `m = eigDim p 1 (t_p(−1)) = (p+1)/2` and the output dimension
  `ℓ = eigDim q 1 (t̃_q(−1)) = (q−1)/2` satisfy `ℓ = m + k − 1`.
* `theoremC_counts_odd`: for `n = 2k + 1` (`σ = η = 1`), `m = (p + t_p(1))/2` and
  `ℓ = (q − t_q(1))/2` satisfy `ℓ = m + k − 1`, whatever the parity of `p`.
* `theoremC_counts_k_zero`: for `n = 1` (`k = 0`) there are fewer output coordinates than input
  coordinates (`ℓ < m`), the case where the paper finds a kernel directly.

These are the `(m + k − 1) × m` shapes fed to Lemma 5.1 with a `(k+1)`-dimensional parameter space.

What this file does NOT prove: the trace formulas (C1–C2), Lemma 5.1, or any frame statement.
-/

namespace Frames

/-- `t_m(σ)`: trace of `c ↦ c(−·)` on `σ`-twisted `m`-periodic sequences. -/
def reflTrace (m : ℕ) (σ : ℤ) : ℤ := if m % 2 = 1 then 1 else 1 + σ

/-- `t̃_m(σ)`: trace of the half-period reflection `y_j ↦ y_{−j−1}`. -/
def halfReflTrace (m : ℕ) (σ : ℤ) : ℤ := if m % 2 = 1 then σ else 0

/-- `(m + η t)/2`: dimension of the `η`-eigenspace of an involution of trace `t` on `ℂᵐ`. -/
def eigDim (m : ℕ) (η t : ℤ) : ℤ := ((m : ℤ) + η * t) / 2

theorem theoremC_counts_even (p k : ℕ) (hp : p % 2 = 1) :
    eigDim p 1 (reflTrace p (-1)) = ((p : ℤ) + 1) / 2 ∧
    eigDim (p + 2 * k) 1 (halfReflTrace (p + 2 * k) (-1)) = ((p + 2 * k : ℕ) - 1 : ℤ) / 2 ∧
    eigDim (p + 2 * k) 1 (halfReflTrace (p + 2 * k) (-1))
      = eigDim p 1 (reflTrace p (-1)) + k - 1 := by
  simp only [eigDim, reflTrace, halfReflTrace]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega

theorem theoremC_counts_odd (p k : ℕ) :
    eigDim (p + 2 * k + 1) (-1) (reflTrace (p + 2 * k + 1) 1)
      = eigDim p 1 (reflTrace p 1) + k - 1 := by
  simp only [eigDim, reflTrace]
  split_ifs <;> omega

theorem theoremC_counts_k_zero (p : ℕ) :
    eigDim (p + 1) (-1) (reflTrace (p + 1) 1) < eigDim p 1 (reflTrace p 1) := by
  simp only [eigDim, reflTrace]
  split_ifs <;> omega

end Frames
