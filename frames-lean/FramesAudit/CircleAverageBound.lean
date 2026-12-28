import Mathlib

/-!
# E6b. Circle average of the growth bound

Roadmap item E6b, the second step of Lemma 3.2 of the paper.

Proved here:

* `circleAverage_im_sq`: the average of `(ℑz)²` over the circle of centre `c` and radius `R` is
  `(ℑc)² + R²/2`.
* `circleAverage_log_norm_le`: if `H` is entire and `‖H(t + is)‖ ≤ C (1 + |s|)^M e^{g s²}` with
  `C ≥ 1` and `g ≥ 0`, then for `R ≥ 0` the average of `log ‖H‖` over that circle is at most
  `g R²/2 + K (1 + log (1 + R))`, where `K = log C + M (1 + log (1 + |ℑc|)) + g (ℑc)²`.
  (The roadmap's `Lγ` is `g` here.)

What this file does NOT prove: the zero count of Lemma 3.2 (E6c).
-/

namespace Frames

open MeasureTheory Real Metric

theorem circleAverage_im_sq (c : ℂ) (R : ℝ) :
    circleAverage (fun z : ℂ => z.im ^ 2) c R = c.im ^ 2 + R ^ 2 / 2 := by
  have h : ∀ θ : ℝ, (circleMap c R θ).im ^ 2 =
      c.im ^ 2 + (2 * c.im * R) * Real.sin θ + R ^ 2 * Real.sin θ ^ 2 := by
    intro θ
    have : (circleMap c R θ).im = c.im + R * Real.sin θ := by
      simp [circleMap, Complex.exp_ofReal_mul_I_im]
    rw [this]
    ring
  rw [circleAverage_def]
  simp only [h]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_sin, integral_sin_sq]
  simp only [Real.sin_zero, Real.cos_zero, Real.sin_two_pi, Real.cos_two_pi, smul_eq_mul]
  have := Real.two_pi_pos.ne'
  field_simp
  ring

theorem circleAverage_log_norm_le {H : ℂ → ℂ} (hH : Differentiable ℂ H) {C g : ℝ} {M : ℕ}
    (hC : 1 ≤ C) (hg : 0 ≤ g)
    (hbound : ∀ t s : ℝ,
      ‖H ((t : ℂ) + Complex.I * s)‖ ≤ C * (1 + |s|) ^ M * Real.exp (g * s ^ 2))
    (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    circleAverage (fun z => Real.log ‖H z‖) c R ≤ g * R ^ 2 / 2 +
      (Real.log C + M * (1 + Real.log (1 + |c.im|)) + g * c.im ^ 2) * (1 + Real.log (1 + R)) := by
  set A : ℝ := Real.log C + M * Real.log ((1 + |c.im|) * (1 + R)) with hA
  have hA0 : 0 ≤ A := by
    have h1 : 0 ≤ Real.log C := Real.log_nonneg hC
    have h2 : 0 ≤ Real.log ((1 + |c.im|) * (1 + R)) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg c.im])
        (by linarith))
    positivity
  have hint : CircleIntegrable (fun z => Real.log ‖H z‖) c R :=
    MeromorphicOn.circleIntegrable_log_norm
      (fun z _ => (hH.analyticAt z).meromorphicAt)
  have hint2 : CircleIntegrable (fun z : ℂ => A + g * z.im ^ 2) c R :=
    ContinuousOn.circleIntegrable' (by fun_prop)
  have hle : ∀ z ∈ sphere c |R|, Real.log ‖H z‖ ≤ A + g * z.im ^ 2 := by
    intro z hz
    have hz' : ‖z - c‖ = R := by
      rwa [mem_sphere, dist_eq_norm, abs_of_nonneg hR] at hz
    have him : |z.im| ≤ |c.im| + R := by
      have h1 := Complex.abs_im_le_norm (z - c)
      rw [Complex.sub_im, hz'] at h1
      have h2 := abs_sub_abs_le_abs_sub z.im c.im
      linarith
    have h0 : 0 ≤ A + g * z.im ^ 2 := by positivity
    rcases eq_or_ne (H z) 0 with hz0 | hz0
    · rw [hz0, norm_zero, Real.log_zero]
      exact h0
    have hb := hbound z.re z.im
    rw [mul_comm Complex.I, Complex.re_add_im] at hb
    have hC0 : 0 < C := lt_of_lt_of_le one_pos hC
    have h1s : (0 : ℝ) < 1 + |z.im| := by positivity
    refine (Real.log_le_log (norm_pos_iff.mpr hz0) hb).trans ?_
    rw [Real.log_mul (mul_pos hC0 (pow_pos h1s M)).ne' (Real.exp_ne_zero _),
      Real.log_mul hC0.ne' (pow_pos h1s M).ne', Real.log_pow, Real.log_exp]
    have h3 : Real.log (1 + |z.im|) ≤ Real.log ((1 + |c.im|) * (1 + R)) :=
      Real.log_le_log h1s (by nlinarith [abs_nonneg c.im, mul_nonneg (abs_nonneg c.im) hR])
    have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) M)
    rw [hA]
    linarith
  refine (circleAverage_mono hint hint2 hle).trans ?_
  have havg : circleAverage (fun z : ℂ => A + g * z.im ^ 2) c R =
      A + g * (c.im ^ 2 + R ^ 2 / 2) := by
    have h1 : CircleIntegrable (fun _ : ℂ => A) c R := circleIntegrable_const _ _ _
    have h2 : CircleIntegrable (fun z : ℂ => g * z.im ^ 2) c R :=
      ContinuousOn.circleIntegrable' (by fun_prop)
    have h3 : circleAverage (fun z : ℂ => g * z.im ^ 2) c R =
        g * circleAverage (fun z : ℂ => z.im ^ 2) c R := by
      have := circleAverage_fun_smul (a := g) (f := fun z : ℂ => z.im ^ 2) (c := c) (R := R)
      simpa only [smul_eq_mul] using this
    rw [circleAverage_fun_add h1 h2, circleAverage_const, h3, circleAverage_im_sq]
  rw [havg, hA, Real.log_mul (by positivity) (by linarith : (1 : ℝ) + R ≠ 0)]
  have hlR : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  have hlc : 0 ≤ Real.log (1 + |c.im|) := Real.log_nonneg (by linarith [abs_nonneg c.im])
  have hlC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  nlinarith [mul_nonneg hlC hlR, mul_nonneg (mul_nonneg hM hlc) hlR, mul_nonneg hM hlR,
    mul_nonneg (mul_nonneg hg (sq_nonneg c.im)) hlR, mul_nonneg hM hlc]

end Frames
