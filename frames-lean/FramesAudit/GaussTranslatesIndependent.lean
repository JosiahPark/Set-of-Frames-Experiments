import FramesAudit.WronskianGaussian
import FramesAudit.GaussianSeriesNonzero

/-!
# E5a. The translates `F(· − jα)` are linearly independent

Roadmap item E5a. §3 of the paper: "If the numbers `e^{2πijα}` are distinct, the functions `F_j` are
nonzero eigenvectors, with distinct eigenvalues, of the translation by `τ` divided by the common
multiplier. Hence they are linearly independent."

Proved here, for `ℜβ > 0` and a bounded, not identically zero coefficient sequence `c`:

* `twistedTau β`: the linear map `(Tf)(z) = e^{−(π²/β − 2πiz)} f(z + τ)` on `ℂ → ℂ`, `τ = iπ/β`.
* `twistedTau_gaussTranslates`: `T F_j = e^{2πijα} F_j` (from E2b).
* `gaussTranslates_ne_zero`: `F_j ≠ 0` (from E2d).
* `linearIndependent_gaussTranslates`: if `j ↦ e^{2πijα}` is injective on `{0, …, N−1}`, the `F_j`
  are linearly independent (Mathlib's independence of eigenvectors with distinct eigenvalues).
* `injective_exp_of_irrational`: for irrational `α` the numbers `e^{2πijα}` are distinct for every `N`.
* `injective_exp_of_rat`: for `α = p/q` with `gcd(p, q) = 1` they are distinct when `N ≤ q`.

What this file does NOT prove: that the Wronskian of the `F_j` is `≢ 0` (E5b), or any frame statement.
-/

namespace Frames

open Complex

/-- The twisted translation `(Tf)(z) = e^{−(π²/β − 2πiz)} f(z + iπ/β)`. -/
noncomputable def twistedTau (β : ℂ) : Module.End ℂ (ℂ → ℂ) where
  toFun f z := Complex.exp (-((Real.pi : ℂ) ^ 2 / β - 2 * Real.pi * Complex.I * z))
    * f (z + Complex.I * Real.pi / β)
  map_add' f g := by
    funext z
    simp only [Pi.add_apply]
    ring
  map_smul' a f := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem twistedTau_apply (β : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    twistedTau β f z = Complex.exp (-((Real.pi : ℂ) ^ 2 / β - 2 * Real.pi * Complex.I * z))
      * f (z + Complex.I * Real.pi / β) := rfl

theorem twistedTau_gaussTranslates {β : ℂ} (hβ : β ≠ 0) (c : ℤ → ℂ) (α : ℝ) (N : ℕ) (j : Fin N) :
    twistedTau β (gaussTranslates β c α N j)
      = Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * α)) • gaussTranslates β c α N j := by
  funext z
  simp only [twistedTau_apply, Pi.smul_apply, smul_eq_mul, gaussTranslates]
  rw [gaussianSeries_sub_add_tau hβ c _ z]
  have h1 : Complex.exp (-((Real.pi : ℂ) ^ 2 / β - 2 * Real.pi * Complex.I * z))
      * Complex.exp ((Real.pi : ℂ) ^ 2 / β - 2 * Real.pi * Complex.I * z) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination (Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * α))
    * gaussianSeries β c (z - (j : ℂ) * α)) * h1

theorem gaussTranslates_ne_zero {β : ℂ} (hu : 0 < β.re) {c : ℤ → ℂ} {M : ℝ}
    (hc : ∀ k, ‖c k‖ ≤ M) (hne : ∃ k, c k ≠ 0) (α : ℝ) (N : ℕ) (j : Fin N) :
    gaussTranslates β c α N j ≠ 0 := by
  obtain ⟨z, hz⟩ := exists_gaussianSeries_ne_zero hu hc hne
  intro h
  have := congrFun h (z + (j : ℂ) * α)
  simp only [gaussTranslates, add_sub_cancel_right, Pi.zero_apply] at this
  exact hz this

theorem linearIndependent_gaussTranslates {β : ℂ} (hu : 0 < β.re) {c : ℤ → ℂ} {M : ℝ}
    (hc : ∀ k, ‖c k‖ ≤ M) (hne : ∃ k, c k ≠ 0) (α : ℝ) (N : ℕ)
    (hinj : Function.Injective fun j : Fin N => Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * α))) :
    LinearIndependent ℂ (gaussTranslates β c α N) := by
  have hβ : β ≠ 0 := fun h => by simp [h] at hu
  refine Module.End.eigenvectors_linearIndependent' (twistedTau β) _ hinj _ fun j => ?_
  exact ⟨Module.End.mem_eigenspace_iff.mpr (twistedTau_gaussTranslates hβ c α N j),
    gaussTranslates_ne_zero hu hc hne α N j⟩

/-- `e^{2πijα} = e^{2πikα}` forces `(j − k)α ∈ ℤ`. -/
theorem exists_int_of_exp_eq {α : ℝ} {j k : ℕ}
    (h : Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * α))
      = Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) * α))) :
    ∃ n : ℤ, ((j : ℝ) - k) * α = n := by
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have h2 : (((((j : ℝ) - k) * α : ℝ) : ℂ) - (n : ℂ)) * (2 * Real.pi * Complex.I) = 0 := by
    push_cast
    linear_combination hn
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h3 := (mul_eq_zero.mp h2).resolve_right hne
  rw [sub_eq_zero] at h3
  exact_mod_cast h3

theorem injective_exp_of_irrational {α : ℝ} (hα : Irrational α) (N : ℕ) :
    Function.Injective fun j : Fin N => Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * α)) := by
  intro j k h
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq (j := j) (k := k) (α := α) (by simpa using h)
  by_contra hjk
  have hne : ((j : ℕ) : ℝ) - (k : ℕ) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast Fin.val_injective.ne hjk
  have : α = n / (((j : ℕ) : ℝ) - (k : ℕ)) := by
    rw [eq_div_iff hne, mul_comm]
    exact hn
  exact hα ⟨(n : ℚ) / (((j : ℕ) : ℚ) - (k : ℕ)), by rw [this]; push_cast; ring⟩

theorem injective_exp_of_rat {p : ℤ} {q : ℕ} (hpq : Int.gcd p q = 1) {N : ℕ} (hN : N ≤ q) :
    Function.Injective fun j : Fin N =>
      Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * ((p : ℝ) / q))) := by
  intro j k h
  obtain ⟨n, hn⟩ := exists_int_of_exp_eq (j := j) (k := k) (α := (p : ℝ) / q) (by simpa using h)
  have hq : (q : ℝ) ≠ 0 := by
    have : 0 < q := lt_of_lt_of_le (Nat.zero_lt_of_lt j.isLt) hN
    exact_mod_cast this.ne'
  -- `(j − k) p = n q`, so `q ∣ (j − k) p`, hence `q ∣ j − k`
  have hint : (((j : ℕ) : ℤ) - (k : ℕ)) * p = n * q := by
    have : (((j : ℕ) : ℝ) - (k : ℕ)) * p = n * q := by
      field_simp at hn
      linarith
    exact_mod_cast this
  have hdvd : (q : ℤ) ∣ ((j : ℕ) : ℤ) - (k : ℕ) := by
    have h1 : (q : ℤ) ∣ (((j : ℕ) : ℤ) - (k : ℕ)) * p := ⟨n, by rw [hint]; ring⟩
    have hcop : IsCoprime (q : ℤ) p := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact hpq
    exact hcop.dvd_of_dvd_mul_right h1
  have hj := j.isLt
  have hk := k.isLt
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : m = 0 := by
    by_contra hm0
    have : (q : ℤ) ≤ |((j : ℕ) : ℤ) - (k : ℕ)| := by
      rw [hm, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ q)]
      exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hm0)
    rw [le_abs] at this
    omega
  rw [hm0, mul_zero, sub_eq_zero] at hm
  exact Fin.ext (by exact_mod_cast hm)

end Frames
