import FramesAudit.Windows

/-!
# F3a. Gaussian sums with bounded coefficients

Roadmap item F3a, the analytic bookkeeping behind §5 of the paper. For `ℜc > 0`, a polynomial `P`,
`β ≠ 0`, `y ∈ ℝ` and a bounded sequence `(a_k)`, the series `∑_k a_k P(y − k/β) e^{−c(y−k/β)²}`
converges absolutely. This is what makes the sampling map of §5 well defined and linear.

* `monomial_gauss_isBigO`, `poly_gauss_isBigO`: `Q(x) e^{ax² + bx} = O(|x|^{−2})` at infinity on `ℝ`
  when `ℜa < 0`.
* `polyGauss_shift_isBigO`: `x ↦ polyGauss c P (y − x/β)` is `O(|x|^{−2})` at infinity.
* `summable_norm_polyGauss_shift`, `summable_polyGauss_shift`: summability over `k ∈ ℤ`, the second
  with bounded coefficients.
* `polyGauss_add`, `polyGauss_smul`, `polyGauss_neg_of_parity`: linearity in the polynomial and the
  parity `g(−t) = ε g(t)` when `P(−X) = ε P`.

What this file does NOT contain: anything about frames. It is used by `TheoremC.lean`.
-/

namespace Frames

open Polynomial Asymptotics Filter Topology

theorem monomial_gauss_isBigO (i : ℕ) {a : ℂ} (ha : a.re < 0) (b : ℂ) :
    (fun x : ℝ => (x : ℂ) ^ i * Complex.exp (a * (x : ℂ) ^ 2 + b * x)) =O[cocompact ℝ]
      (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
  have h1 : (fun x : ℝ => (x : ℂ) ^ i) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (i : ℝ)) := by
    refine isBigO_of_le _ fun x => le_of_eq ?_
    rw [Real.rpow_natCast]
    simp
  have h2 := (cexp_neg_quadratic_isLittleO_abs_rpow_cocompact ha b (-(i : ℝ) - 2)).isBigO
  have h3 := h1.mul h2
  have hne : ∀ᶠ x : ℝ in cocompact ℝ, x ≠ 0 := by
    filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with x hx
    simpa using hx
  refine h3.congr' (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [hne] with x hx
  rw [← Real.rpow_add (abs_pos.mpr hx)]
  congr 1
  ring

theorem poly_gauss_isBigO (Q : ℂ[X]) {a : ℂ} (ha : a.re < 0) (b : ℂ) :
    (fun x : ℝ => Q.eval (x : ℂ) * Complex.exp (a * (x : ℂ) ^ 2 + b * x)) =O[cocompact ℝ]
      (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
  have h : (fun x : ℝ => Q.eval (x : ℂ) * Complex.exp (a * (x : ℂ) ^ 2 + b * x)) =
      fun x : ℝ => ∑ i ∈ Finset.range (Q.natDegree + 1),
        Q.coeff i * ((x : ℂ) ^ i * Complex.exp (a * (x : ℂ) ^ 2 + b * x)) := by
    funext x
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  refine (IsBigO.sum (s := Finset.range (Q.natDegree + 1)) fun i _ =>
    (monomial_gauss_isBigO i ha b).const_mul_left (Q.coeff i)).congr_left fun x => ?_
  simp only [Finset.sum_apply]

theorem polyGauss_shift_eq (c : ℂ) (P : ℂ[X]) {β : ℝ} (hβ : β ≠ 0) (y x : ℝ) :
    polyGauss c P (y - x / β) =
      Complex.exp (-c * (y : ℂ) ^ 2) *
        ((P.comp (C (y : ℂ) - C ((β : ℂ)⁻¹) * X)).eval (x : ℂ) *
          Complex.exp ((((-(1 / β ^ 2) : ℝ) : ℂ) * c) * (x : ℂ) ^ 2 + (2 * c * y / β) * x)) := by
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  simp only [polyGauss, eval_comp, eval_sub, eval_C, eval_mul, eval_X]
  have he : Complex.exp (-c * ((y - x / β : ℝ) : ℂ) ^ 2) =
      Complex.exp (-c * (y : ℂ) ^ 2) *
        Complex.exp ((((-(1 / β ^ 2) : ℝ) : ℂ) * c) * (x : ℂ) ^ 2 + (2 * c * y / β) * x) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  rw [he]
  push_cast
  rw [show (y : ℂ) - (β : ℂ)⁻¹ * x = y - x / β by field_simp]
  ring

theorem polyGauss_shift_isBigO {c : ℂ} (hc : 0 < c.re) (P : ℂ[X]) {β : ℝ} (hβ : β ≠ 0) (y : ℝ) :
    (fun x : ℝ => polyGauss c P (y - x / β)) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
  have ha : ((((-(1 / β ^ 2) : ℝ) : ℂ) * c)).re < 0 := by
    rw [Complex.re_ofReal_mul]
    have : 0 < 1 / β ^ 2 := by positivity
    nlinarith
  have h := (poly_gauss_isBigO (P.comp (C (y : ℂ) - C ((β : ℂ)⁻¹) * X)) ha
    (2 * c * y / β)).const_mul_left (Complex.exp (-c * (y : ℂ) ^ 2))
  refine h.congr' (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun _ => rfl)
  exact (polyGauss_shift_eq c P hβ y x).symm

theorem summable_norm_polyGauss_shift {c : ℂ} (hc : 0 < c.re) (P : ℂ[X]) {β : ℝ} (hβ : β ≠ 0)
    (y : ℝ) : Summable fun k : ℤ => ‖polyGauss c P (y - k / β)‖ := by
  have hs : Summable fun n : ℤ => |(n : ℝ)| ^ (-(2 : ℝ)) := Real.summable_abs_int_rpow one_lt_two
  have h := (polyGauss_shift_isBigO hc P hβ y).comp_tendsto Int.tendsto_coe_cofinite
  refine summable_of_isBigO (g := fun n : ℤ => |(n : ℝ)| ^ (-(2 : ℝ))) hs ?_
  exact isBigO_norm_left.mpr h

theorem summable_polyGauss_shift {c : ℂ} (hc : 0 < c.re) (P : ℂ[X]) {β : ℝ} (hβ : β ≠ 0)
    (y : ℝ) {a : ℤ → ℂ} {M : ℝ} (hM : ∀ k, ‖a k‖ ≤ M) :
    Summable fun k : ℤ => a k * polyGauss c P (y - k / β) := by
  refine Summable.of_norm_bounded ((summable_norm_polyGauss_shift hc P hβ y).mul_left M)
    fun k => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM k) (norm_nonneg _)

theorem polyGauss_add (c : ℂ) (P Q : ℂ[X]) (t : ℝ) :
    polyGauss c (P + Q) t = polyGauss c P t + polyGauss c Q t := by
  simp [polyGauss, add_mul]

theorem polyGauss_smul (c : ℂ) (s : ℂ) (P : ℂ[X]) (t : ℝ) :
    polyGauss c (s • P) t = s * polyGauss c P t := by
  simp [polyGauss, mul_assoc]

theorem polyGauss_neg_of_parity (c : ℂ) {P : ℂ[X]} {ε : ℂ} (hP : P.comp (-X) = ε • P) (t : ℝ) :
    polyGauss c P (-t) = ε * polyGauss c P t := by
  have h := congrArg (fun Q : ℂ[X] => Q.eval (t : ℂ)) hP
  simp only [eval_comp, eval_neg, eval_X, eval_smul, smul_eq_mul] at h
  simp only [polyGauss]
  push_cast
  rw [h, neg_sq]
  ring

end Frames
