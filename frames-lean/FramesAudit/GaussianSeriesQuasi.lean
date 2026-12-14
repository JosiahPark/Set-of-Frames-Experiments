import FramesAudit.GaussianSeries

/-!
# E2b. Quasi-periodicity and translations of the Gaussian series

Roadmap item E2b. For `F(z) = ∑ₖ cₖ e^{−β(z−k)²}` (`gaussianSeries β c`, E2a) and `τ = iπ/β`, §3 of the
paper uses the quasi-periodicity

`F(z + τ) = e^{π²/β − 2πiz} F(z)`.

Proved here, for every `β ≠ 0` and every coefficient sequence `c` (no summability is needed, since
the identities hold term by term and `tsum` commutes with multiplication by a constant and with
reindexing):

* `gauss_term_add_tau`: `e^{−β(z+τ−k)²} = e^{π²/β − 2πiz} e^{−β(z−k)²}` for `k ∈ ℤ`.
* `gaussianSeries_add_tau`: the quasi-periodicity above.
* `gaussianSeries_sub_add_tau`: for the translate `F(· − a)`,
  `F(z − a + τ) = e^{2πia} · e^{π²/β − 2πiz} F(z − a)`. With `a = jα` this says that the translates
  `F_j = F(· − jα)` of §3 are eigenvectors, with eigenvalues `e^{2πijα}`, of translation by `τ`
  divided by the common multiplier (the input of E5).
* `gaussianSeries_add_int`: `F_c(z + n) = F_{c(· + n)}(z)` for `n ∈ ℤ`.
* `gaussianSeries_smul`, `gaussianSeries_add`: linearity in `c` (the second for bounded `c`, `ℜβ > 0`).

What this file does NOT prove: growth of derivatives (E2c), `F ≢ 0` (E2d), Wronskians (E3), or any
frame statement.
-/

namespace Frames

open Complex

theorem gauss_term_add_tau {β : ℂ} (hβ : β ≠ 0) (z : ℂ) (k : ℤ) :
    Complex.exp (-β * (z + Complex.I * Real.pi / β - k) ^ 2)
      = Complex.exp ((Real.pi : ℂ) ^ 2 / β - 2 * Real.pi * Complex.I * z)
        * Complex.exp (-β * (z - k) ^ 2) := by
  have hsplit : -β * (z + Complex.I * Real.pi / β - k) ^ 2
      = ((Real.pi : ℂ) ^ 2 / β - 2 * Real.pi * Complex.I * z) + -β * (z - k) ^ 2
        + (k : ℤ) * (2 * Real.pi * Complex.I) := by
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `F(z + τ) = e^{π²/β − 2πiz} F(z)` with `τ = iπ/β`. -/
theorem gaussianSeries_add_tau {β : ℂ} (hβ : β ≠ 0) (c : ℤ → ℂ) (z : ℂ) :
    gaussianSeries β c (z + Complex.I * Real.pi / β)
      = Complex.exp ((Real.pi : ℂ) ^ 2 / β - 2 * Real.pi * Complex.I * z) * gaussianSeries β c z := by
  rw [gaussianSeries_def, gaussianSeries_def, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [gauss_term_add_tau hβ z k]
  ring

/-- Translates `F(· − a)` are eigenvectors of translation by `τ` divided by the common multiplier
`e^{π²/β − 2πiz}`, with eigenvalue `e^{2πia}`. -/
theorem gaussianSeries_sub_add_tau {β : ℂ} (hβ : β ≠ 0) (c : ℤ → ℂ) (a z : ℂ) :
    gaussianSeries β c (z + Complex.I * Real.pi / β - a)
      = Complex.exp (2 * Real.pi * Complex.I * a)
        * (Complex.exp ((Real.pi : ℂ) ^ 2 / β - 2 * Real.pi * Complex.I * z)
          * gaussianSeries β c (z - a)) := by
  rw [show z + Complex.I * Real.pi / β - a = (z - a) + Complex.I * Real.pi / β by ring,
    gaussianSeries_add_tau hβ c (z - a), ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- `F_c(z + n) = F_{c(· + n)}(z)`: integer translation shifts the coefficients. -/
theorem gaussianSeries_add_int (β : ℂ) (c : ℤ → ℂ) (z : ℂ) (n : ℤ) :
    gaussianSeries β c (z + n) = gaussianSeries β (fun k => c (k + n)) z := by
  rw [gaussianSeries_def, gaussianSeries_def, ← (Equiv.addRight n).tsum_eq]
  refine tsum_congr fun m => ?_
  simp only [Equiv.coe_addRight]
  congr 2
  push_cast
  ring

theorem gaussianSeries_smul (β a : ℂ) (c : ℤ → ℂ) (z : ℂ) :
    gaussianSeries β (fun k => a * c k) z = a * gaussianSeries β c z := by
  rw [gaussianSeries_def, gaussianSeries_def, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  ring

theorem gaussianSeries_add {β : ℂ} (hu : 0 < β.re) {c d : ℤ → ℂ} {M N : ℝ}
    (hc : ∀ k, ‖c k‖ ≤ M) (hd : ∀ k, ‖d k‖ ≤ N) (z : ℂ) :
    gaussianSeries β (fun k => c k + d k) z = gaussianSeries β c z + gaussianSeries β d z := by
  rw [gaussianSeries_def, gaussianSeries_def, gaussianSeries_def,
    ← (summable_gaussianSeries_term hu hc z).tsum_add (summable_gaussianSeries_term hu hd z)]
  refine tsum_congr fun k => ?_
  ring

end Frames
