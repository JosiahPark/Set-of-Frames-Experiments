import FramesAudit.GaussTranslatesIndependent

/-!
# E5b. The Wronskian of linearly independent analytic functions is `≢ 0`

Roadmap item E5b. §3 of the paper: "the `F_j` are linearly independent, so their Wronskian `W_N` is
not identically zero." This is the classical fact that linearly independent analytic functions have
a Wronskian that is not identically zero (it fails for smooth functions).

Proved here:

* `wronskian_congr_of_eventuallyEq`: the Wronskian at `z` depends only on the germs of the `f_j` at `z`.
* `wronskian_mul_left_of_analyticAt`: the common-factor rule `Wr(g f₀, …) = g^N Wr(f₀, …)` at a point
  where `g` and the `f_j` are analytic (E3a needs them entire).
* `wronskian_cons_one`: `Wr(1, h₀, …, h_{N−1}) = Wr(h₀', …, h_{N−1}')` (expansion along column 0).
* `exists_dependence_of_wronskian_eq_zero`: if `f₀, …, f_{N−1}` are holomorphic on a nonempty
  connected open set `U` and their Wronskian vanishes on `U`, there are constants `a ≠ 0` with
  `∑ a_j f_j = 0` on `U`. Induction on `N`: near a point where `f₀ ≠ 0`, put `h_k = f_{k+1}/f₀`; then
  `Wr(f) = f₀^{N+1} Wr(h₀', …)`, so by induction `∑ b_k h_k' = 0` with `b ≠ 0`, hence
  `∑ b_k h_k = C` near that point, and the identity theorem carries `∑ b_k f_{k+1} − C f₀ = 0` to `U`.
* `exists_wronskian_ne_zero`: linearly independent entire functions have a Wronskian `≢ 0`.
* `exists_gaussWronskian_ne_zero`: `W_N = Wr(F(· − jα)) ≢ 0` when the `e^{2πijα}` are distinct
  (with E5a); `exists_gaussWronskian_ne_zero_of_irrational` for irrational `α`.

What this file does NOT prove: the vanishing order of a Wronskian (E4), the zero count of Lemma 3.2
(E6), or any frame statement.
-/

namespace Frames

open Filter Topology Matrix

theorem wronskian_congr_of_eventuallyEq {N : ℕ} {f g : Fin N → ℂ → ℂ} {z : ℂ}
    (h : ∀ j, f j =ᶠ[𝓝 z] g j) : wronskian f z = wronskian g z := by
  simp only [wronskian_def]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  exact (h j).iteratedDeriv_eq i

/-- The common-factor rule at a point where all functions are analytic. -/
theorem wronskian_mul_left_of_analyticAt {N : ℕ} {g : ℂ → ℂ} {f : Fin N → ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g z) (hf : ∀ j, AnalyticAt ℂ (f j) z) :
    wronskian (fun j w => g w * f j w) z = g z ^ N * wronskian f z := by
  set L : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i l =>
    if (l : ℕ) ≤ i then ((i : ℕ).choose (i - l) : ℂ) * iteratedDeriv (i - l) g z else 0
  set B : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun l j => iteratedDeriv l (f j) z
  have hA : (Matrix.of fun i j : Fin N => iteratedDeriv i (fun w => g w * f j w) z) = L * B := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply, iteratedDeriv_fun_mul hg.contDiffAt (hf j).contDiffAt,
      sum_range_eq_sum_fin_ite i.isLt]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [L, B, Matrix.of_apply]
    split_ifs with h
    · rw [Nat.sub_sub_self h]
    · ring
  have hL : L.IsLowerTriangular := by
    intro i l hil
    simp only [L, Matrix.of_apply]
    exact ite_eq_right (not_le.mpr hil)
  have hdiag : ∀ i, L i i = g z := by
    intro i
    simp [L]
  rw [wronskian_def, hA, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL]
  simp only [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- `Wr(1, h₀, …, h_{N−1}) = Wr(h₀', …, h_{N−1}')`. -/
theorem wronskian_cons_one {N : ℕ} (h : Fin N → ℂ → ℂ) (z : ℂ) :
    wronskian (Fin.cons (fun _ => (1 : ℂ)) h : Fin (N + 1) → ℂ → ℂ) z
      = wronskian (fun k => deriv (h k)) z := by
  rw [wronskian_def, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hzero : ∀ i : Fin N, (-1 : ℂ) ^ ((i.succ : Fin (N + 1)) : ℕ)
      * (Matrix.of fun i j : Fin (N + 1) =>
          iteratedDeriv i ((Fin.cons (fun _ => (1 : ℂ)) h : Fin (N + 1) → ℂ → ℂ) j) z) i.succ 0
      * ((Matrix.of fun i j : Fin (N + 1) =>
          iteratedDeriv i ((Fin.cons (fun _ => (1 : ℂ)) h : Fin (N + 1) → ℂ → ℂ) j) z).submatrix
            i.succ.succAbove Fin.succ).det = 0 := by
    intro i
    simp [iteratedDeriv_const]
  rw [Finset.sum_eq_zero fun i _ => hzero i, add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, Fin.cons_zero, iteratedDeriv_const,
    ite_true, Fin.succAbove_zero, wronskian_def]
  congr 1
  ext i k
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ, Fin.val_succ, iteratedDeriv_succ']

/-- If holomorphic functions on a nonempty connected open set have a Wronskian vanishing there, they
satisfy a nontrivial linear relation there. -/
theorem exists_dependence_of_wronskian_eq_zero :
    ∀ (N : ℕ) {U : Set ℂ}, IsOpen U → IsPreconnected U → U.Nonempty →
      ∀ (f : Fin N → ℂ → ℂ), (∀ j, DifferentiableOn ℂ (f j) U) → (∀ z ∈ U, wronskian f z = 0) →
      ∃ a : Fin N → ℂ, a ≠ 0 ∧ ∀ z ∈ U, ∑ j, a j * f j z = 0
  | 0, U, _, _, ⟨z, hz⟩, f, _, hW => by
    exfalso
    have := hW z hz
    rw [wronskian_def, Matrix.det_fin_zero] at this
    exact one_ne_zero this
  | N + 1, U, hU, hUc, _, f, hf, hW => by
    by_cases h0 : ∀ z ∈ U, f 0 z = 0
    · refine ⟨Pi.single 0 1, fun h => by simpa using congrFun h 0, fun z hz => ?_⟩
      rw [Fin.sum_univ_succ]
      simp [h0 z hz]
    push Not at h0
    obtain ⟨z₀, hz₀U, hz₀⟩ := h0
    -- a ball `V` around `z₀`, inside `U`, on which `f₀ ≠ 0`
    have hcont : ContinuousAt (f 0) z₀ :=
      ((hf 0).differentiableAt (hU.mem_nhds hz₀U)).continuousAt
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      ((hU.eventually_mem hz₀U).and (hcont.eventually_ne hz₀))
    set V := Metric.ball z₀ r with hVdef
    have hVo : IsOpen V := Metric.isOpen_ball
    have hVc : IsPreconnected V := (convex_ball z₀ r).isPreconnected
    have hz₀V : z₀ ∈ V := Metric.mem_ball_self hr
    have hVU : V ⊆ U := fun z hz => (hball z hz).1
    have hV0 : ∀ z ∈ V, f 0 z ≠ 0 := fun z hz => (hball z hz).2
    -- the quotients `h_k = f_{k+1} / f₀` and their derivatives `g_k`
    set h : Fin N → ℂ → ℂ := fun k z => f k.succ z / f 0 z with hdef
    have hh : ∀ k, DifferentiableOn ℂ (h k) V := fun k =>
      ((hf k.succ).mono hVU).div ((hf 0).mono hVU) hV0
    set g : Fin N → ℂ → ℂ := fun k => deriv (h k) with gdef
    have hg : ∀ k, DifferentiableOn ℂ (g k) V := fun k => (hh k).deriv hVo
    -- `Wr(f) = f₀^{N+1} Wr(g)` on `V`, so `Wr(g) = 0` on `V`
    have hWg : ∀ z ∈ V, wronskian g z = 0 := by
      intro z hz
      have hzU := hVU hz
      have e1 : wronskian f z = wronskian (fun j w => f 0 w
          * (Fin.cons (fun _ => (1 : ℂ)) h : Fin (N + 1) → ℂ → ℂ) j w) z := by
        apply wronskian_congr_of_eventuallyEq
        intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · filter_upwards with w
          simp
        · filter_upwards [hVo.mem_nhds hz] with w hw
          simp only [Fin.cons_succ, hdef]
          rw [mul_comm, div_mul_cancel₀ _ (hV0 w hw)]
      have ha0 : AnalyticAt ℂ (f 0) z := (hf 0).analyticAt (hU.mem_nhds hzU)
      have hacons : ∀ j, AnalyticAt ℂ
          ((Fin.cons (fun _ => (1 : ℂ)) h : Fin (N + 1) → ℂ → ℂ) j) z := by
        intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · simpa using analyticAt_const
        · simpa using (hh k).analyticAt (hVo.mem_nhds hz)
      rw [wronskian_mul_left_of_analyticAt ha0 hacons, wronskian_cons_one] at e1
      have := hW z hzU
      rw [e1] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (hV0 z hz))
    -- by induction, `∑ b_k g_k = 0` on `V` with `b ≠ 0`
    obtain ⟨b, hb0, hb⟩ :=
      exists_dependence_of_wronskian_eq_zero N hVo hVc ⟨z₀, hz₀V⟩ g hg hWg
    -- so `∑ b_k h_k` is a constant `C` on `V`
    have hH : DifferentiableOn ℂ (fun z => ∑ k, b k * h k z) V :=
      DifferentiableOn.fun_sum fun k _ => (hh k).const_mul (b k)
    have hH' : V.EqOn (deriv fun z => ∑ k, b k * h k z) 0 := by
      intro z hz
      have hd : ∀ k, DifferentiableAt ℂ (h k) z := fun k =>
        (hh k).differentiableAt (hVo.mem_nhds hz)
      rw [deriv_fun_sum fun k _ => (hd k).const_mul (b k)]
      simp only [deriv_const_mul _ (hd _), Pi.zero_apply]
      exact hb z hz
    obtain ⟨C, hC⟩ := hVo.exists_is_const_of_deriv_eq_zero hVc hH hH'
    -- the relation `−C f₀ + ∑ b_k f_{k+1} = 0`
    refine ⟨Fin.cons (-C) b, fun ha => hb0 ?_, ?_⟩
    · funext k
      simpa using congrFun ha k.succ
    have hF : AnalyticOnNhd ℂ (fun z => ∑ j, (Fin.cons (-C) b : Fin (N + 1) → ℂ) j * f j z) U :=
      (DifferentiableOn.fun_sum fun j _ => (hf j).const_mul _).analyticOnNhd hU
    have hFz : (fun z => ∑ j, (Fin.cons (-C) b : Fin (N + 1) → ℂ) j * f j z) =ᶠ[𝓝 z₀] 0 := by
      filter_upwards [hVo.mem_nhds hz₀V] with w hw
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Pi.zero_apply]
      have key : (∑ k, b k * h k w) * f 0 w = ∑ k, b k * f k.succ w := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hdef]
        rw [mul_assoc, div_mul_cancel₀ _ (hV0 w hw)]
      rw [hC w hw] at key
      linear_combination (-1 : ℂ) * key
    intro z hz
    exact hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hz₀U hFz hz

/-- Linearly independent entire functions have a Wronskian that is not identically zero. -/
theorem exists_wronskian_ne_zero {N : ℕ} {f : Fin N → ℂ → ℂ} (hf : ∀ j, Differentiable ℂ (f j))
    (hli : LinearIndependent ℂ f) : ∃ z, wronskian f z ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha0, ha⟩ := exists_dependence_of_wronskian_eq_zero N isOpen_univ
    isPreconnected_univ Set.univ_nonempty f (fun j => (hf j).differentiableOn) fun z _ => hcon z
  apply ha0
  funext j
  refine Fintype.linearIndependent_iff.mp hli a ?_ j
  funext z
  simpa [Finset.sum_apply] using ha z (Set.mem_univ z)

/-- `W_N = Wr(F(· − jα)) ≢ 0` when the numbers `e^{2πijα}`, `0 ≤ j < N`, are distinct. -/
theorem exists_gaussWronskian_ne_zero {β : ℂ} (hu : 0 < β.re) {c : ℤ → ℂ} {M : ℝ}
    (hc : ∀ k, ‖c k‖ ≤ M) (hne : ∃ k, c k ≠ 0) (α : ℝ) (N : ℕ)
    (hinj : Function.Injective fun j : Fin N => Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * α))) :
    ∃ z, gaussWronskian β c α N z ≠ 0 :=
  exists_wronskian_ne_zero (differentiable_gaussTranslates hu hc α N)
    (linearIndependent_gaussTranslates hu hc hne α N hinj)

theorem exists_gaussWronskian_ne_zero_of_irrational {β : ℂ} (hu : 0 < β.re) {c : ℤ → ℂ} {M : ℝ}
    (hc : ∀ k, ‖c k‖ ≤ M) (hne : ∃ k, c k ≠ 0) {α : ℝ} (hα : Irrational α) (N : ℕ) :
    ∃ z, gaussWronskian β c α N z ≠ 0 :=
  exists_gaussWronskian_ne_zero hu hc hne α N (injective_exp_of_irrational hα N)

end Frames
