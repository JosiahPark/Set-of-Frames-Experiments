import FramesAudit.GaussianSeries

/-!
# E2d. The Gaussian series does not vanish identically

Roadmap item E2d. §3 of the paper: "The function `F` cannot vanish identically: multiplying by
`e^{βz²}` and evaluating at `z = iθ/(2β)` gives an absolutely convergent Fourier series with
coefficients `c_k e^{−βk²}`, whose uniqueness would force every `c_k = 0`."

Proved here, for `ℜβ > 0` and bounded `c`, exactly this argument:

* `integral_exp_int_mul_I`: `∫₀^{2π} e^{i(n−j)θ} dθ = 2π` if `n = j` and `0` otherwise.
* `gaussianSeries_on_line`: `e^{βz²} F(z) = ∑ₖ cₖ e^{−βk²} e^{ikθ}` at `z = iθ/(2β)`.
* `integral_gaussianSeries_on_line`: coefficient recovery,
  `∫₀^{2π} e^{βz(θ)²} F(z(θ)) e^{−ijθ} dθ = 2π c_j e^{−βj²}` with `z(θ) = iθ/(2β)`.
* `eq_zero_of_gaussianSeries_line_eq_zero`: if `F` vanishes on the line `{iθ/(2β) : θ ∈ ℝ}`, then `c = 0`.
* `exists_gaussianSeries_ne_zero`: if `c ≠ 0` then `F(z) ≠ 0` for some `z` (`F ≢ 0`).

What this file does NOT prove: Wronskians (E3–E5), the zero count (E6), or any frame statement.
-/

namespace Frames

open Complex MeasureTheory intervalIntegral

theorem integral_exp_int_mul_I (n j : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (((n : ℂ) - j) * Complex.I * θ)
      = if n = j then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp
  · have hc : ((n : ℂ) - j) * Complex.I ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      rw [sub_ne_zero]
      exact_mod_cast h
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp (((n : ℂ) - j) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have : ((n : ℂ) - j) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)
          = ((n - j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [h2]
    simp

theorem gaussianSeries_on_line {β : ℂ} (hβ : β ≠ 0) (c : ℤ → ℂ) (θ : ℝ) :
    Complex.exp (β * (Complex.I * θ / (2 * β)) ^ 2) * gaussianSeries β c (Complex.I * θ / (2 * β))
      = ∑' k : ℤ, c k * Complex.exp (-β * (0 - k) ^ 2) * Complex.exp ((k : ℂ) * Complex.I * θ) := by
  rw [gaussianSeries_def, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [mul_left_comm, mul_assoc, ← Complex.exp_add, mul_assoc, ← Complex.exp_add]
  congr 2
  field_simp
  ring

/-- Coefficient recovery: `∫₀^{2π} e^{βz(θ)²} F(z(θ)) e^{−ijθ} dθ = 2π c_j e^{−βj²}`. -/
theorem integral_gaussianSeries_on_line {β : ℂ} (hu : 0 < β.re) {c : ℤ → ℂ} {M : ℝ}
    (hc : ∀ k, ‖c k‖ ≤ M) (j : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (β * (Complex.I * θ / (2 * β)) ^ 2) * gaussianSeries β c (Complex.I * θ / (2 * β))
        * Complex.exp (-(j : ℂ) * Complex.I * θ)
      = 2 * Real.pi * (c j * Complex.exp (-β * (0 - j) ^ 2)) := by
  have hβ : β ≠ 0 := fun h => by simp [h] at hu
  set a : ℤ → ℂ := fun k => c k * Complex.exp (-β * (0 - k) ^ 2)
  have ha : Summable (fun k => ‖a k‖) := summable_norm_gaussianSeries_term hu hc 0
  set Fn : ℤ → ℝ → ℂ := fun n θ => a n * Complex.exp (((n : ℂ) - j) * Complex.I * θ)
  have hnorm : ∀ n θ, ‖Fn n θ‖ = ‖a n‖ := by
    intro n θ
    simp only [Fn, norm_mul]
    rw [show ((n : ℂ) - j) * Complex.I * θ = (((n - j : ℤ) : ℝ) * θ : ℝ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsumF : ∀ θ, Summable (fun n => Fn n θ) := fun θ =>
    Summable.of_norm (ha.congr fun n => (hnorm n θ).symm)
  -- the integrand is the sum of `Fn n`
  have hint : ∀ θ : ℝ,
      Complex.exp (β * (Complex.I * θ / (2 * β)) ^ 2) * gaussianSeries β c (Complex.I * θ / (2 * β))
        * Complex.exp (-(j : ℂ) * Complex.I * θ) = ∑' n, Fn n θ := by
    intro θ
    rw [gaussianSeries_on_line hβ c θ, ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    simp only [Fn, a]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [hint]
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := 2 * Real.pi) (F := Fn) (f := fun θ => ∑' n, Fn n θ)
    (fun n _ => ‖a n‖)
    (fun n => (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun n => Filter.Eventually.of_forall fun θ _ => le_of_eq (hnorm n θ))
    (Filter.Eventually.of_forall fun _ _ => ha)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ => (hsumF θ).hasSum)
  have hval : ∀ n, ∫ θ in (0 : ℝ)..(2 * Real.pi), Fn n θ
      = if n = j then a j * (2 * Real.pi : ℂ) else 0 := by
    intro n
    simp only [Fn]
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  simp_rw [hval] at hsum
  rw [← (hasSum_ite_eq j (a j * (2 * Real.pi : ℂ))).unique hsum]
  ring

theorem eq_zero_of_gaussianSeries_line_eq_zero {β : ℂ} (hu : 0 < β.re) {c : ℤ → ℂ} {M : ℝ}
    (hc : ∀ k, ‖c k‖ ≤ M) (h0 : ∀ θ : ℝ, gaussianSeries β c (Complex.I * θ / (2 * β)) = 0) :
    ∀ k, c k = 0 := by
  intro k
  have h := integral_gaussianSeries_on_line hu hc k
  simp only [h0, mul_zero, zero_mul, intervalIntegral.integral_zero] at h
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  have := (mul_eq_zero.mp h.symm).resolve_left hpi
  exact (mul_eq_zero.mp this).resolve_right (Complex.exp_ne_zero _)

/-- `F ≢ 0` when `c ≠ 0`. -/
theorem exists_gaussianSeries_ne_zero {β : ℂ} (hu : 0 < β.re) {c : ℤ → ℂ} {M : ℝ}
    (hc : ∀ k, ‖c k‖ ≤ M) (hne : ∃ k, c k ≠ 0) : ∃ z, gaussianSeries β c z ≠ 0 := by
  by_contra! h
  obtain ⟨k, hk⟩ := hne
  exact hk (eq_zero_of_gaussianSeries_line_eq_zero hu hc (fun θ => h _) k)

end Frames
