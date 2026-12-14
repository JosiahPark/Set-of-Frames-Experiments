import FramesAudit.Wronskian
import FramesAudit.GaussianSeriesQuasi
import FramesAudit.GaussianSeriesDeriv

/-!
# E3b. The Wronskian `W_N` of the translates of the Gaussian series

Roadmap item E3b. For the Gaussian series `F = gaussianSeries β c` (E2a) and real `α`, §3 of the paper
sets `F_j(z) = F(z − jα)` for `0 ≤ j < N` and `W_N = Wr(F₀, …, F_{N−1})`, and uses

`W_N(z + τ) = e^{Nπ²/β − 2πiNz + πiαN(N−1)} W_N(z)`,   `|W_N(t + is)| ≤ C_N (1 + |s|)^{N(N−1)/2} e^{Nγs²}`,

with `τ = iπ/β` and `γ = |β|²/ℜβ`.

Proved here, for `ℜβ > 0` and bounded `c`:

* `gaussTranslates`, `gaussWronskian`: the functions `F_j` and `W_N` (definitions).
* `differentiable_gaussTranslates`: each `F_j` is entire.
* `sum_fin_cast_mul_two`, `sum_fin_val`: `∑_{j<N} j = N(N−1)/2`, in `ℂ` and in `ℕ`.
* `gaussWronskian_add_tau`: the quasi-periodicity of `W_N`, from E2b (each `F_j` is an eigenvector
  of translation by `τ` over the common multiplier) and the rules of E3a.
* `norm_gaussWronskian_le`: the growth bound, from E2c and the permutation expansion of the
  determinant.

What this file does NOT prove: that `W_N ≢ 0` (E5), its vanishing order (E4), or any frame statement.
-/

namespace Frames

open Complex Matrix Finset

/-- The translates `F_j(z) = F(z − jα)`, `0 ≤ j < N`. -/
noncomputable def gaussTranslates (β : ℂ) (c : ℤ → ℂ) (α : ℝ) (N : ℕ) : Fin N → ℂ → ℂ :=
  fun j w => gaussianSeries β c (w - (j : ℂ) * α)

/-- `W_N = Wr(F₀, …, F_{N−1})`. -/
noncomputable def gaussWronskian (β : ℂ) (c : ℤ → ℂ) (α : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  wronskian (gaussTranslates β c α N) z

theorem differentiable_gaussTranslates {β : ℂ} (hu : 0 < β.re) {c : ℤ → ℂ} {M : ℝ}
    (hc : ∀ k, ‖c k‖ ≤ M) (α : ℝ) (N : ℕ) (j : Fin N) :
    Differentiable ℂ (gaussTranslates β c α N j) :=
  (differentiable_gaussianSeries hu hc).comp (differentiable_id.sub_const _)

theorem sum_fin_cast_mul_two (N : ℕ) : (∑ j : Fin N, ((j : ℕ) : ℂ)) * 2 = N * (N - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (j : ℂ)) N]
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    ring

theorem sum_fin_val (N : ℕ) : ∑ j : Fin N, (j : ℕ) = N * (N - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => j) N, Finset.sum_range_id]

/-- `W_N(z + τ) = e^{Nπ²/β − 2πiNz + πiαN(N−1)} W_N(z)` with `τ = iπ/β`. -/
theorem gaussWronskian_add_tau {β : ℂ} (hu : 0 < β.re) {c : ℤ → ℂ} {M : ℝ}
    (hc : ∀ k, ‖c k‖ ≤ M) (α : ℝ) (N : ℕ) (z : ℂ) :
    gaussWronskian β c α N (z + Complex.I * Real.pi / β)
      = Complex.exp (N * ((Real.pi : ℂ) ^ 2 / β) - 2 * Real.pi * Complex.I * N * z
          + Real.pi * Complex.I * α * N * (N - 1)) * gaussWronskian β c α N z := by
  have hβ : β ≠ 0 := fun h => by simp [h] at hu
  set τ : ℂ := Complex.I * Real.pi / β
  set m : ℂ → ℂ := fun w => Complex.exp ((Real.pi : ℂ) ^ 2 / β - 2 * Real.pi * Complex.I * w)
  set v : Fin N → ℂ := fun j => Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * α))
  have hfun : (fun (j : Fin N) (w : ℂ) => gaussTranslates β c α N j (w + τ))
      = fun j w => v j * ((fun (j : Fin N) (w : ℂ) => m w * gaussTranslates β c α N j w) j w) := by
    funext j w
    simp only [gaussTranslates, v, m, τ]
    exact gaussianSeries_sub_add_tau hβ c _ w
  have hm : Differentiable ℂ m := by fun_prop
  rw [gaussWronskian, ← wronskian_comp_add_const, hfun, wronskian_const_mul,
    wronskian_mul_left hm (differentiable_gaussTranslates hu hc α N), ← gaussWronskian,
    ← mul_assoc]
  congr 1
  simp only [v, m]
  rw [← Complex.exp_sum, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have hs : ∑ j : Fin N, 2 * Real.pi * Complex.I * ((j : ℂ) * α)
      = Real.pi * Complex.I * α * ((∑ j : Fin N, ((j : ℕ) : ℂ)) * 2) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hs, sum_fin_cast_mul_two]
  ring

/-- `|W_N(t + is)| ≤ C_N (1 + |s|)^{N(N−1)/2} e^{Nγ s²}`. -/
theorem norm_gaussWronskian_le {β : ℂ} (hu : 0 < β.re) {c : ℤ → ℂ} {M : ℝ}
    (hc : ∀ k, ‖c k‖ ≤ M) (α : ℝ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t s : ℝ,
      ‖gaussWronskian β c α N ((t : ℂ) + Complex.I * s)‖
        ≤ C * (1 + |s|) ^ (N * (N - 1) / 2) * Real.exp (N * gaussGamma β * s ^ 2) := by
  choose C hC0 hC using fun i => norm_iteratedDeriv_gaussianSeries_le hu hc i
  set K : ℝ := 1 + ∑ i ∈ range N, C i
  have hK0 : 0 ≤ K := by
    have := Finset.sum_nonneg (s := range N) fun i _ => hC0 i
    linarith
  have hCK : ∀ i : Fin N, C i ≤ K := by
    intro i
    have := Finset.single_le_sum (s := range N) (fun i _ => hC0 i) (Finset.mem_range.mpr i.isLt)
    linarith
  refine ⟨(N.factorial : ℝ) * K ^ N, by positivity, fun t s => ?_⟩
  set x : ℝ := 1 + |s|
  set e : ℝ := Real.exp (gaussGamma β * s ^ 2)
  have hx : 0 ≤ x := by positivity
  have he : 0 ≤ e := (Real.exp_pos _).le
  -- entries of the Wronskian matrix
  have hentry : ∀ i j : Fin N, ‖iteratedDeriv i (gaussTranslates β c α N j)
      ((t : ℂ) + Complex.I * s)‖ ≤ K * x ^ (i : ℕ) * e := by
    intro i j
    have h1 : iteratedDeriv i (gaussTranslates β c α N j) ((t : ℂ) + Complex.I * s)
        = iteratedDeriv i (gaussianSeries β c) (((t - (j : ℕ) * α : ℝ) : ℂ) + Complex.I * s) := by
      rw [show gaussTranslates β c α N j = fun w => gaussianSeries β c (w - (j : ℂ) * α) from rfl,
        iteratedDeriv_comp_sub_const]
      push_cast
      ring_nf
    rw [h1]
    refine (hC i (t - (j : ℕ) * α) s).trans ?_
    gcongr
    exact hCK i
  -- the permutation expansion of the determinant
  have hperm : ∀ σ : Equiv.Perm (Fin N),
      ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j, iteratedDeriv (σ j) (gaussTranslates β c α N j)
        ((t : ℂ) + Complex.I * s)‖ ≤ K ^ N * x ^ (N * (N - 1) / 2) * e ^ N := by
    intro σ
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [norm_mul, hsign, one_mul, norm_prod]
    calc ∏ j, ‖iteratedDeriv (σ j) (gaussTranslates β c α N j) ((t : ℂ) + Complex.I * s)‖
        ≤ ∏ j, (K * x ^ ((σ j : Fin N) : ℕ) * e) :=
          Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => hentry (σ j) j)
      _ = K ^ N * x ^ (∑ j, ((σ j : Fin N) : ℕ)) * e ^ N := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
            Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = K ^ N * x ^ (N * (N - 1) / 2) * e ^ N := by
          rw [Equiv.sum_comp σ (fun j => (j : ℕ)), sum_fin_val]
  have hexp : e ^ N = Real.exp (N * gaussGamma β * s ^ 2) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [gaussWronskian, wronskian_def, Matrix.det_apply']
  calc ‖∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ)
        * ∏ j, (Matrix.of fun i j : Fin N => iteratedDeriv i (gaussTranslates β c α N j)
          ((t : ℂ) + Complex.I * s)) (σ j) j‖
      ≤ ∑ σ : Equiv.Perm (Fin N), ‖((Equiv.Perm.sign σ : ℤ) : ℂ)
        * ∏ j, (Matrix.of fun i j : Fin N => iteratedDeriv i (gaussTranslates β c α N j)
          ((t : ℂ) + Complex.I * s)) (σ j) j‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin N), K ^ N * x ^ (N * (N - 1) / 2) * e ^ N :=
        Finset.sum_le_sum fun σ _ => by simpa only [Matrix.of_apply] using hperm σ
    _ = (N.factorial : ℝ) * K ^ N * x ^ (N * (N - 1) / 2) * Real.exp (N * gaussGamma β * s ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          hexp]
        ring

end Frames
