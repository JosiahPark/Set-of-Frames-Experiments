import FramesAudit.GaussianSeries

/-!
# E2c. Growth of the derivatives of the Gaussian series

Roadmap item E2c. §3 of the paper uses, for `F(z) = ∑ₖ cₖ e^{−β(z−k)²}` with bounded `c` and
`u = ℜβ > 0`, constants `C_j` with

`|F^{(j)}(t + is)| ≤ C_j (1 + |s|)^j e^{γ s²}`,   `γ = |β|²/u`.

Proved here:

* `gaussGamma_nonneg`: `γ ≥ 0`.
* `norm_iteratedDeriv_gaussianSeries_le`: the bound above for every `j`, for `ℜβ > 0` and `‖c_k‖ ≤ M`.

The proof is the Cauchy estimate on the circle of radius `r = 1/(1 + |s|)` around `t + is`, fed by
the bound `|F(t' + is')| ≤ C e^{γ s'²}` of E2a (`norm_gaussianSeries_le`). On that circle
`s'² ≤ (|s| + r)² ≤ s² + 3`, so the factor `e^{γ s'²}` costs only the constant `e^{3γ}`, and
`r^{−j} = (1 + |s|)^j`.

What this file does NOT prove: the Wronskian bounds (E3), `F ≢ 0` (E2d), or any frame statement.
-/

namespace Frames

open Complex Metric

theorem gaussGamma_nonneg {β : ℂ} (hu : 0 < β.re) : 0 ≤ gaussGamma β := by
  unfold gaussGamma
  positivity

/-- `|F^{(j)}(t + is)| ≤ C_j (1 + |s|)^j e^{γ s²}`. -/
theorem norm_iteratedDeriv_gaussianSeries_le {β : ℂ} (hu : 0 < β.re) {c : ℤ → ℂ} {M : ℝ}
    (hc : ∀ k, ‖c k‖ ≤ M) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t s : ℝ,
      ‖iteratedDeriv j (gaussianSeries β c) ((t : ℂ) + Complex.I * s)‖
        ≤ C * (1 + |s|) ^ j * Real.exp (gaussGamma β * s ^ 2) := by
  obtain ⟨C₀, hC₀, hF⟩ := norm_gaussianSeries_le hu hc
  have hγ := gaussGamma_nonneg hu
  refine ⟨j.factorial * (C₀ * Real.exp (3 * gaussGamma β)), by positivity, fun t s => ?_⟩
  set z : ℂ := (t : ℂ) + Complex.I * s
  have hs1 : 0 < 1 + |s| := by positivity
  set r : ℝ := 1 / (1 + |s|)
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    rw [div_le_one hs1]
    linarith [abs_nonneg s]
  have hsr : |s| * r ≤ 1 := by
    rw [show |s| * r = |s| / (1 + |s|) by ring, div_le_one hs1]
    linarith
  -- the bound for `F` on the circle of radius `r` around `z`
  have hsphere : ∀ w ∈ sphere z r,
      ‖gaussianSeries β c w‖ ≤ C₀ * Real.exp (3 * gaussGamma β) * Real.exp (gaussGamma β * s ^ 2) := by
    intro w hw
    have hw' : ‖w - z‖ = r := by rwa [mem_sphere_iff_norm] at hw
    have him : |w.im - s| ≤ r := by
      have h := Complex.abs_im_le_norm (w - z)
      rw [hw'] at h
      simpa [z] using h
    have hwrep : w = ((w.re : ℝ) : ℂ) + Complex.I * ((w.im : ℝ) : ℂ) := by
      conv_lhs => rw [← Complex.re_add_im w]
      ring
    have hsq : w.im ^ 2 ≤ s ^ 2 + 3 := by
      have h1 : |w.im| ≤ |s| + r := by
        have := abs_sub_abs_le_abs_sub w.im s
        linarith
      have h2 : w.im ^ 2 ≤ (|s| + r) ^ 2 := by
        rw [← sq_abs w.im]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h3 : (|s| + r) ^ 2 ≤ s ^ 2 + 3 := by
        have : (|s| + r) ^ 2 = |s| ^ 2 + 2 * (|s| * r) + r ^ 2 := by ring
        rw [this, sq_abs]
        nlinarith
      linarith
    rw [hwrep]
    calc ‖gaussianSeries β c (((w.re : ℝ) : ℂ) + Complex.I * ((w.im : ℝ) : ℂ))‖
        ≤ C₀ * Real.exp (gaussGamma β * w.im ^ 2) := hF w.re w.im
      _ ≤ C₀ * Real.exp (gaussGamma β * (s ^ 2 + 3)) := by
          gcongr
      _ = C₀ * Real.exp (3 * gaussGamma β) * Real.exp (gaussGamma β * s ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have hdiff : DiffContOnCl ℂ (gaussianSeries β c) (ball z r) :=
    (differentiable_gaussianSeries hu hc).diffContOnCl
  have hcauchy := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hdiff hsphere
  calc ‖iteratedDeriv j (gaussianSeries β c) z‖
      ≤ j.factorial * (C₀ * Real.exp (3 * gaussGamma β) * Real.exp (gaussGamma β * s ^ 2)) / r ^ j :=
        hcauchy
    _ = j.factorial * (C₀ * Real.exp (3 * gaussGamma β)) * (1 + |s|) ^ j
          * Real.exp (gaussGamma β * s ^ 2) := by
        simp only [r, one_div, inv_pow, div_inv_eq_mul]
        ring

end Frames
