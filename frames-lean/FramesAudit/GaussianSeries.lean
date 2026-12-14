import FramesAudit.Gaussian

/-!
# E2a. The Gaussian series `F(z) = ∑ₖ cₖ e^{−β(z−k)²}`: convergence, entireness, growth

Roadmap item E2a. §3 of the paper attaches to a bounded coefficient sequence `c : ℤ → ℂ` the series
`F(z) = ∑_{k∈ℤ} c_k e^{−β(z−k)²}` with `u = ℜβ > 0`, and uses that it is entire with
`|F(t + is)| ≤ C e^{γ s²}`, `γ = |β|²/u`.

Proved here, for `ℜβ > 0` and `‖c_k‖ ≤ M` for all `k`:

* `gaussianSeries β c` is the series (a `tsum`), with unfolding lemma `gaussianSeries_def`.
* `norm_gauss_term_le`: on the disc `‖z‖ ≤ R`, `‖e^{−β(z−k)²}‖ ≤ e^{|β|R²} e^{−uk² + 2|β|R|k|}`.
* `summable_norm_gaussianSeries_term`, `summable_gaussianSeries_term`: absolute convergence at every `z`.
* `differentiable_gaussianSeries`: `F` is entire (locally uniform convergence).
* `tsum_exp_neg_sq_shift_le`: `∑_k e^{−u(x−k)²} ≤ e^u ∑_m e^{−um²/2}` for every real `x`.
* `norm_gaussianSeries_le`: `‖F(t + is)‖ ≤ C e^{γ s²}` for all real `t, s`, with `C` depending only on
  `M` and `β`.

What this file does NOT prove: the growth of the derivatives `F^{(j)}` (E2c), the quasi-periodicity
(E2b), that `F ≢ 0` when `c ≠ 0` (E2d), or any frame statement.
-/

namespace Frames

open Complex

/-- The Gaussian series `F(z) = ∑_{k ∈ ℤ} c_k e^{−β(z−k)²}` of §3. -/
noncomputable def gaussianSeries (β : ℂ) (c : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℤ, c k * Complex.exp (-β * (z - k) ^ 2)

theorem gaussianSeries_def (β : ℂ) (c : ℤ → ℂ) (z : ℂ) :
    gaussianSeries β c z = ∑' k : ℤ, c k * Complex.exp (-β * (z - k) ^ 2) := rfl

/-- The summable majorant `k ↦ e^{−π(T k² − 2S|k|)}` from Mathlib's Jacobi theta bounds. -/
theorem summable_theta_bound (S : ℝ) {T : ℝ} (hT : 0 < T) :
    Summable (fun k : ℤ => Real.exp (-Real.pi * (T * (k : ℝ) ^ 2 - 2 * S * |(k : ℝ)|))) := by
  simpa only [pow_zero, one_mul, Int.cast_abs] using summable_pow_mul_jacobiTheta₂_term_bound S hT 0

theorem norm_gauss_term_le (β z : ℂ) (k : ℤ) {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖Complex.exp (-β * (z - k) ^ 2)‖ ≤ Real.exp (‖β‖ * R ^ 2) *
      Real.exp (-Real.pi * (β.re / Real.pi * (k : ℝ) ^ 2 - 2 * (‖β‖ * R / Real.pi) * |(k : ℝ)|)) := by
  rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hexp : (-β * (z - k) ^ 2).re
      = -(β * z ^ 2).re + 2 * (k : ℝ) * (β * z).re - (k : ℝ) ^ 2 * β.re := by
    have : -β * (z - k) ^ 2 = -(β * z ^ 2) + 2 * (k : ℂ) * (β * z) - ((k : ℝ) : ℂ) ^ 2 * β := by
      push_cast; ring
    rw [this]
    simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, sq]
    norm_num
  rw [hexp]
  have h1 : -(β * z ^ 2).re ≤ ‖β‖ * R ^ 2 := by
    have := neg_le_abs (β * z ^ 2).re
    have h2 : |(β * z ^ 2).re| ≤ ‖β * z ^ 2‖ := Complex.abs_re_le_norm _
    have h3 : ‖β * z ^ 2‖ ≤ ‖β‖ * R ^ 2 := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz 2) (norm_nonneg β)
    linarith
  have h4 : 2 * (k : ℝ) * (β * z).re ≤ 2 * |(k : ℝ)| * (‖β‖ * R) := by
    have h5 : (k : ℝ) * (β * z).re ≤ |(k : ℝ)| * (‖β‖ * R) := by
      calc (k : ℝ) * (β * z).re ≤ |(k : ℝ) * (β * z).re| := le_abs_self _
        _ = |(k : ℝ)| * |(β * z).re| := abs_mul _ _
        _ ≤ |(k : ℝ)| * (‖β‖ * R) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc |(β * z).re| ≤ ‖β * z‖ := Complex.abs_re_le_norm _
            _ = ‖β‖ * ‖z‖ := norm_mul _ _
            _ ≤ ‖β‖ * R := mul_le_mul_of_nonneg_left hz (norm_nonneg β)
    linarith
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrhs : ‖β‖ * R ^ 2 + -Real.pi * (β.re / Real.pi * (k : ℝ) ^ 2
      - 2 * (‖β‖ * R / Real.pi) * |(k : ℝ)|)
      = ‖β‖ * R ^ 2 - (k : ℝ) ^ 2 * β.re + 2 * |(k : ℝ)| * (‖β‖ * R) := by
    field_simp
    ring
  rw [hrhs]
  linarith

theorem summable_norm_gaussianSeries_term {β : ℂ} (hu : 0 < β.re) {c : ℤ → ℂ} {M : ℝ}
    (hc : ∀ k, ‖c k‖ ≤ M) (z : ℂ) :
    Summable (fun k : ℤ => ‖c k * Complex.exp (-β * (z - k) ^ 2)‖) := by
  have hT : 0 < β.re / Real.pi := div_pos hu Real.pi_pos
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    (((summable_theta_bound (‖β‖ * ‖z‖ / Real.pi) hT).mul_left
      (Real.exp (‖β‖ * ‖z‖ ^ 2))).mul_left M)
  rw [norm_mul]
  exact mul_le_mul (hc k) (norm_gauss_term_le β z k le_rfl) (norm_nonneg _)
    ((norm_nonneg _).trans (hc k))

theorem summable_gaussianSeries_term {β : ℂ} (hu : 0 < β.re) {c : ℤ → ℂ} {M : ℝ}
    (hc : ∀ k, ‖c k‖ ≤ M) (z : ℂ) :
    Summable (fun k : ℤ => c k * Complex.exp (-β * (z - k) ^ 2)) :=
  (summable_norm_gaussianSeries_term hu hc z).of_norm

theorem differentiable_gaussianSeries {β : ℂ} (hu : 0 < β.re) {c : ℤ → ℂ} {M : ℝ}
    (hc : ∀ k, ‖c k‖ ≤ M) : Differentiable ℂ (gaussianSeries β c) := by
  intro z
  set R : ℝ := ‖z‖ + 1
  have hT : 0 < β.re / Real.pi := div_pos hu Real.pi_pos
  have hdiff : DifferentiableOn ℂ
      (fun w : ℂ => ∑' k : ℤ, c k * Complex.exp (-β * (w - k) ^ 2)) (Metric.ball 0 R) := by
    refine differentiableOn_tsum_of_summable_norm
      (((summable_theta_bound (‖β‖ * R / Real.pi) hT).mul_left (Real.exp (‖β‖ * R ^ 2))).mul_left M)
      (fun k => ?_) Metric.isOpen_ball (fun k w hw => ?_)
    · exact (Differentiable.const_mul (by fun_prop) _).differentiableOn
    · have hw' : ‖w‖ ≤ R := by
        rw [Metric.mem_ball, dist_zero_right] at hw
        exact hw.le
      rw [norm_mul]
      exact mul_le_mul (hc k) (norm_gauss_term_le β w k hw') (norm_nonneg _)
        ((norm_nonneg _).trans (hc k))
  have hz : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)

/-- For `|y| ≤ 1`: `e^{−u(y−m)²} ≤ e^u e^{−um²/2}`, since `(y − m)² ≥ m²/2 − y²`. -/
theorem exp_neg_sq_shift_le {u : ℝ} (hu : 0 < u) {y : ℝ} (hy : |y| ≤ 1) (m : ℝ) :
    Real.exp (-u * (y - m) ^ 2) ≤ Real.exp u * Real.exp (-Real.pi * (u / (2 * Real.pi) * m ^ 2
      - 2 * 0 * |m|)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have hy2 : y ^ 2 ≤ 1 := by
    have := sq_abs y
    nlinarith [abs_nonneg y]
  have hsq : m ^ 2 / 2 - y ^ 2 ≤ (y - m) ^ 2 := by nlinarith [sq_nonneg (y * 2 - m)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have : u + -Real.pi * (u / (2 * Real.pi) * m ^ 2 - 2 * 0 * |m|) = u - u * (m ^ 2 / 2) := by
    field_simp
    ring
  rw [this]
  nlinarith

theorem summable_exp_neg_sq_shift {u : ℝ} (hu : 0 < u) (x : ℝ) :
    Summable (fun k : ℤ => Real.exp (-u * (x - k) ^ 2)) := by
  have hT : 0 < u / (2 * Real.pi) := div_pos hu (by positivity)
  set n : ℤ := round x
  have hy : |x - n| ≤ 1 := (abs_sub_round x).trans (by norm_num)
  have hs : Summable (fun m : ℤ => Real.exp (-u * ((x - n) - m) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun m => (Real.exp_pos _).le)
      (fun m => exp_neg_sq_shift_le hu hy m)
      ((summable_theta_bound 0 hT).mul_left (Real.exp u))
  have := (Equiv.subRight n).summable_iff.mpr hs
  refine this.congr fun k => ?_
  simp only [Function.comp_apply, Equiv.subRight_apply]
  congr 1
  push_cast
  ring

theorem tsum_exp_neg_sq_shift_le {u : ℝ} (hu : 0 < u) (x : ℝ) :
    ∑' k : ℤ, Real.exp (-u * (x - k) ^ 2) ≤
      Real.exp u * ∑' m : ℤ, Real.exp (-Real.pi * (u / (2 * Real.pi) * (m : ℝ) ^ 2
        - 2 * 0 * |(m : ℝ)|)) := by
  have hT : 0 < u / (2 * Real.pi) := div_pos hu (by positivity)
  set n : ℤ := round x
  have hy : |x - n| ≤ 1 := (abs_sub_round x).trans (by norm_num)
  have hre : ∑' k : ℤ, Real.exp (-u * (x - k) ^ 2)
      = ∑' m : ℤ, Real.exp (-u * ((x - n) - m) ^ 2) := by
    rw [← (Equiv.addRight n).tsum_eq]
    refine tsum_congr fun m => ?_
    simp only [Equiv.coe_addRight]
    congr 1
    push_cast
    ring
  rw [hre, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun m => exp_neg_sq_shift_le hu hy m) ?_
    ((summable_theta_bound 0 hT).mul_left (Real.exp u))
  refine Summable.of_nonneg_of_le (fun m => (Real.exp_pos _).le)
    (fun m => exp_neg_sq_shift_le hu hy m) ((summable_theta_bound 0 hT).mul_left (Real.exp u))

/-- The growth bound `|F(t + is)| ≤ C e^{γ s²}` of §3, `γ = |β|²/ℜβ`. -/
theorem norm_gaussianSeries_le {β : ℂ} (hu : 0 < β.re) {c : ℤ → ℂ} {M : ℝ}
    (hc : ∀ k, ‖c k‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t s : ℝ,
      ‖gaussianSeries β c ((t : ℂ) + Complex.I * s)‖ ≤ C * Real.exp (gaussGamma β * s ^ 2) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hc 0)
  set K : ℝ := Real.exp β.re * ∑' m : ℤ, Real.exp (-Real.pi * (β.re / (2 * Real.pi) * (m : ℝ) ^ 2
    - 2 * 0 * |(m : ℝ)|))
  have hK : 0 ≤ K := mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => (Real.exp_pos _).le)
  refine ⟨M * K, mul_nonneg hM hK, fun t s => ?_⟩
  set z : ℂ := (t : ℂ) + Complex.I * s
  set x : ℝ := t - β.im / β.re * s
  have hterm : ∀ k : ℤ, ‖c k * Complex.exp (-β * (z - k) ^ 2)‖
      ≤ M * (Real.exp (gaussGamma β * s ^ 2) * Real.exp (-β.re * (x - k) ^ 2)) := by
    intro k
    rw [norm_mul]
    refine mul_le_mul (hc k) (le_of_eq ?_) (norm_nonneg _) hM
    have := norm_exp_gauss_shift β hu t s k
    simp only [z, x]
    rw [show (t : ℂ) + Complex.I * s - ((k : ℝ) : ℂ) = (t : ℂ) + Complex.I * s - (k : ℂ) by
      push_cast; ring] at this
    rw [this]
    ring_nf
  have hsum := summable_norm_gaussianSeries_term hu hc z
  have hsumx := summable_exp_neg_sq_shift hu x
  calc ‖gaussianSeries β c z‖ ≤ ∑' k : ℤ, ‖c k * Complex.exp (-β * (z - k) ^ 2)‖ :=
        norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k : ℤ, M * (Real.exp (gaussGamma β * s ^ 2) * Real.exp (-β.re * (x - k) ^ 2)) :=
        Summable.tsum_le_tsum hterm hsum ((hsumx.mul_left _).mul_left M)
    _ = M * (Real.exp (gaussGamma β * s ^ 2) * ∑' k : ℤ, Real.exp (-β.re * (x - k) ^ 2)) := by
        rw [tsum_mul_left, tsum_mul_left]
    _ ≤ M * (Real.exp (gaussGamma β * s ^ 2) * K) := by
        gcongr
        exact tsum_exp_neg_sq_shift_le hu x
    _ = M * K * Real.exp (gaussGamma β * s ^ 2) := by ring

end Frames
