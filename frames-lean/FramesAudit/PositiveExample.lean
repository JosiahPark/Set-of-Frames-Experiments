import Mathlib

/-!
# H1. Positivity of the quadratic–Gaussian window of §7

Roadmap item H1. §7 of the paper exhibits a non-frame window `(t² − λ₋) e^{−πt²}` at area `2/3`,
where `λ₋` is a root of an explicit quadratic built from Gaussian sums, enclosed in a negative
interval by a directed-interval computation.

Proved here:

* `quadGauss_pos`: if `λ < 0`, then `(t² − λ) e^{−πt²} > 0` for every real `t`.
* `quadGauss_pos_of_bracket`: the same for every `λ` in an interval `[a, b]` with `b < 0`. The
  paper's bracket for `λ₋` is to be passed as the hypothesis `λ ∈ [a, b]`.

What this file does NOT prove: the bracket for `λ₋` (roadmap H2), that `λ₋` is negative, or that
the window fails to generate a frame.
-/

namespace Frames

/-- The quadratic–Gaussian window `(t² − λ) e^{−πt²}`. -/
noncomputable def quadGauss (lam : ℝ) (t : ℝ) : ℝ := (t ^ 2 - lam) * Real.exp (-Real.pi * t ^ 2)

theorem quadGauss_pos {lam : ℝ} (hlam : lam < 0) (t : ℝ) : 0 < quadGauss lam t := by
  unfold quadGauss
  have : 0 < t ^ 2 - lam := by nlinarith [sq_nonneg t]
  exact mul_pos this (Real.exp_pos _)

theorem quadGauss_pos_of_bracket {a b lam : ℝ} (hb : b < 0) (h : lam ∈ Set.Icc a b) (t : ℝ) :
    0 < quadGauss lam t :=
  quadGauss_pos (lt_of_le_of_lt h.2 hb) t

end Frames
