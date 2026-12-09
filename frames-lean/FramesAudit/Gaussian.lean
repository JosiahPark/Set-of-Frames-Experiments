import Mathlib

/-!
# E1 (first part). The square-completion identity of §3

Roadmap item E1, first part. For `β` with `u = ℜβ > 0`, `v = ℑβ` and `γ = |β|²/u`, the paper uses

`|e^{−β(t + is − k)²}| = e^{γ s²} · exp[−u (t − k − (v/u) s)²]`.

Proved here: `norm_exp_gauss_shift`, exactly this identity for real `t, s, k`.

What this file does NOT prove: the second part of E1 (the leading coefficient `(−2β)^j` of
`D^j φ_β / φ_β`), the growth bound for the Gaussian series (E2), or any frame statement.
-/

namespace Frames

open Complex

/-- `γ = |β|²/ℜβ`. -/
noncomputable def gaussGamma (β : ℂ) : ℝ := (β.re ^ 2 + β.im ^ 2) / β.re

theorem norm_exp_gauss_shift (β : ℂ) (hu : 0 < β.re) (t s k : ℝ) :
    ‖Complex.exp (-β * ((t : ℂ) + Complex.I * s - k) ^ 2)‖
      = Real.exp (gaussGamma β * s ^ 2) * Real.exp (-β.re * (t - k - β.im / β.re * s) ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  have hre : (-β * ((t : ℂ) + Complex.I * s - k) ^ 2).re
      = -β.re * ((t - k) ^ 2 - s ^ 2) + 2 * β.im * (t - k) * s := by
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre, gaussGamma]
  have hu' : β.re ≠ 0 := hu.ne'
  field_simp
  ring

end Frames
