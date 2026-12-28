import FramesAudit.KernelToSeries
import FramesAudit.ObliqueZeroCount
import FramesAudit.WronskianNonzero
import FramesAudit.JetMultiplicity

/-!
# F1b. The key inequality `m_N ≤ Nδ`

Roadmap item F1b, the heart of the proof of Theorem D (§3 of the paper). Let `F = gaussianSeries b a`
with `ℜb > 0` and `a ≠ 0` bounded, and suppose `Q_s(D)F(y + jδ) = 0` for all `j ∈ ℤ` and all `s`,
where the `Q_s ≠ 0` have strictly increasing degrees `d_s`.

Proved here:

* `analyticOrderAt_add_nsmul_quasi`: the zeros of `W_N` and their orders are `τ`-periodic.
* `key_inequality`: `jetMult d N ≤ Nδ` for every `N` such that the numbers `e^{2πijδ}`, `0 ≤ j < N`,
  are distinct.

The proof applies E4 at every point `y + kδ` to the translates `F(· − jδ)`, moves the zeros of
their Wronskian by the quasi-periodicity E3b, and applies Lemma 3.2 (E6c) with the growth bound of
E3b and the non-vanishing of E5b. No named hypothesis is used.

What this file does NOT prove: any frame statement.
-/

namespace Frames

open Polynomial

/-- The order of vanishing of `W_N` is invariant under `z ↦ z + τ`, `τ = iπ/b`. -/
theorem analyticOrderAt_gaussWronskian_add_tau {b : ℂ} (hu : 0 < b.re) {a : ℤ → ℂ} {M : ℝ}
    (ha : ∀ k, ‖a k‖ ≤ M) (α : ℝ) (N : ℕ)
    (hW : Differentiable ℂ (gaussWronskian b a α N)) (z : ℂ) :
    analyticOrderAt (gaussWronskian b a α N) (z + Complex.I * Real.pi / b) =
      analyticOrderAt (gaussWronskian b a α N) z := by
  set τ : ℂ := Complex.I * Real.pi / b with hτ
  set W := gaussWronskian b a α N with hWdef
  set E : ℂ → ℂ := fun w => Complex.exp (N * ((Real.pi : ℂ) ^ 2 / b) -
    2 * Real.pi * Complex.I * N * w + Real.pi * Complex.I * α * N * (N - 1)) with hE
  have h1 : analyticOrderAt (fun w => W (w + τ)) z = analyticOrderAt W (z + τ) := by
    have h := analyticOrderAt_comp_of_deriv_ne_zero (f := W) (g := fun w => w + τ) (z₀ := z)
      (by fun_prop) (by simp)
    exact h
  have h2 : (fun w => W (w + τ)) = E * W := by
    funext w
    exact gaussWronskian_add_tau hu ha α N w
  have hEan : AnalyticAt ℂ E z := by
    rw [hE]
    exact (by fun_prop : Differentiable ℂ _).analyticAt z
  have h3 : analyticOrderAt E z = 0 :=
    hEan.analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero _)
  rw [← h1, h2, analyticOrderAt_mul hEan (hW.analyticAt z), h3, zero_add]

theorem analyticOrderAt_add_int_mul_of_periodic {W : ℂ → ℂ} {τ : ℂ}
    (h : ∀ z, analyticOrderAt W (z + τ) = analyticOrderAt W z) (n : ℤ) (z : ℂ) :
    analyticOrderAt W (z + n * τ) = analyticOrderAt W z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← ih, ← h (z + ((n : ℤ) : ℂ) * τ)]
    congr 1
    push_cast
    ring
  | pred n ih =>
    rw [← ih, ← h (z + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ)]
    congr 1
    push_cast
    ring

/-- **The key inequality** `m_N ≤ Nδ` (§3, proof of Theorem D). -/
theorem key_inequality {b : ℂ} (hu : 0 < b.re) {a : ℤ → ℂ} {M : ℝ} (ha : ∀ k, ‖a k‖ ≤ M)
    (hne : ∃ k, a k ≠ 0) {δ : ℝ} (hδ : 0 < δ) {y : ℂ} {r : ℕ} {d : Fin r → ℕ}
    (hd : StrictMono d) (Q : Fin r → ℂ[X]) (hQ0 : ∀ s, Q s ≠ 0) (hQd : ∀ s, (Q s).natDegree = d s)
    (hrel : ∀ s, ∀ j : ℤ, polyD (gaussianSeries b a) (y + j * (δ : ℂ)) (Q s) = 0) (N : ℕ)
    (hinj : Function.Injective fun j : Fin N =>
      Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * δ))) :
    (jetMult d N : ℝ) ≤ N * δ := by
  have hdiff := differentiable_gaussTranslates hu ha δ N
  set f := gaussTranslates b a δ N with hf
  have hWd : Differentiable ℂ (gaussWronskian b a δ N) := fun z =>
    ((wronskian_vanishesTo f hdiff z (fun _ => 0)
      fun _ _ hk => absurd hk (Nat.not_lt_zero _)).analytic).differentiableAt
  -- zeros at the points `y + kδ`
  have hzk : ∀ k : ℤ, (jetMult d N : ℕ∞) ≤
      analyticOrderAt (gaussWronskian b a δ N) (y + k * (δ : ℂ)) := by
    intro k
    refine lemma31_order f hdiff (y + k * (δ : ℂ)) d hd fun s => ⟨fun n => (Q s).coeff n, ?_, ?_⟩
    · rw [← hQd s]
      exact leadingCoeff_ne_zero.mpr (hQ0 s)
    · intro j
      have h := hrel s (k - (j : ℕ))
      rw [polyD_apply, sum_over_range _ (by simp), hQd s] at h
      rw [← h]
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 1
      have e : f j = fun w => gaussianSeries b a (w - (j : ℕ) * (δ : ℂ)) := rfl
      rw [e, iteratedDeriv_comp_sub_const]
      push_cast
      ring_nf
  have hzero : ∀ p : ℤ × ℤ, (jetMult d N : ℕ∞) ≤
      analyticOrderAt (gaussWronskian b a δ N)
        (latticePt y δ (Complex.I * Real.pi / b) p) := by
    intro p
    rw [latticePt, analyticOrderAt_add_int_mul_of_periodic
      (analyticOrderAt_gaussWronskian_add_tau hu ha δ N hWd) p.2]
    exact hzk p.1
  have hb0 : b ≠ 0 := fun h => by simp [h] at hu
  have hnorm : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have hγ : 0 < gaussGamma b := by
    unfold gaussGamma
    positivity
  have hτim : (Complex.I * Real.pi / b).im = Real.pi / gaussGamma b := by
    have e : (Complex.I * Real.pi / b).im = Real.pi * b.re / Complex.normSq b := by
      simp [Complex.div_im]
    rw [e, gaussGamma, Complex.normSq_eq_norm_sq]
    have := hu.ne'
    have := hnorm.ne'
    field_simp
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  obtain ⟨C, -, hC⟩ := norm_gaussWronskian_le hu ha δ N
  exact oblique_zero_count hWd (exists_gaussWronskian_ne_zero hu ha hne δ N hinj) hγ
    (Nat.cast_nonneg N) hC y hδ hτim hzero

end Frames
