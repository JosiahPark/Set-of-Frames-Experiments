import FramesAudit.GaussianDerivative
import FramesAudit.GaussianSeries
import FramesAudit.TheoremEFailure

/-!
# F1a. From a bounded kernel to the Gaussian series

Roadmap item F1a, the first paragraph of §3 of the paper. Let `a` be a bounded kernel of the windows
`Pᵢ e^{−ct²}` at `x` on `αℤ × βℤ`, put `b = c/β²`, `δ = αβ` and `F = gaussianSeries b a`.

Proved here:

* `polyD F z`: the linear map `Q ↦ (Q(D)F)(z)` (a definition).
* `hasSum_iteratedDeriv_gaussianSeries`: the series `F` may be differentiated term by term.
* `gaussOp`, `natDegree_gaussOp`, `gaussOp_surj`: the operator `Q ↦ Q(D)e^{−bz²}/e^{−bz²}` on
  polynomials preserves degrees, and every polynomial has a preimage.
* `polyD_gaussianSeries`: `(Q(D)F)(z) = ∑ₖ aₖ (gaussOp Q)(z − k) e^{−b(z−k)²}`.
* `exists_relation_of_kernel`: for every `d` in the degree set of the span of the `Pᵢ` there is
  `Q ≠ 0` of degree `d` with `(Q(D)F)(βx + jδ) = 0` for all `j ∈ ℤ`.

What this file does NOT prove: the key inequality (F1b) or any frame statement. No named
hypothesis is used.
-/

namespace Frames

open Polynomial Filter Topology

/-- `Q ↦ (Q(D)F)(z)`, that is `∑ₖ qₖ F^{(k)}(z)`. -/
noncomputable def polyD (F : ℂ → ℂ) (z : ℂ) : ℂ[X] →ₗ[ℂ] ℂ :=
  lsum fun k => (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (iteratedDeriv k F z)

theorem polyD_apply (F : ℂ → ℂ) (z : ℂ) (Q : ℂ[X]) :
    polyD F z Q = Q.sum fun k q => q * iteratedDeriv k F z := by
  simp [polyD, lsum_apply]

theorem iteratedDeriv_gauss_term (b a : ℂ) (j : ℕ) (k : ℤ) (z : ℂ) :
    iteratedDeriv j (fun w : ℂ => a * Complex.exp (-b * (w - k) ^ 2)) z =
      a * ((gaussDerivPoly b j).eval (z - k) * Complex.exp (-b * (z - k) ^ 2)) := by
  rw [iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_sub_const j (fun w : ℂ => Complex.exp (-b * w ^ 2)) (k : ℂ)]
  simp only [iteratedDeriv_gauss]

theorem tendstoLocallyUniformlyOn_gaussianSeries {b : ℂ} (hu : 0 < b.re) {a : ℤ → ℂ} {M : ℝ}
    (ha : ∀ k, ‖a k‖ ≤ M) :
    TendstoLocallyUniformlyOn (fun (s : Finset ℤ) (w : ℂ) =>
      ∑ k ∈ s, a k * Complex.exp (-b * (w - k) ^ 2)) (gaussianSeries b a) atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hT : 0 < b.re / Real.pi := div_pos hu Real.pi_pos
  refine tendstoUniformlyOn_tsum
    (((summable_theta_bound (‖b‖ * R / Real.pi) hT).mul_left (Real.exp (‖b‖ * R ^ 2))).mul_left M)
    fun k w hw => ?_
  have hw' : ‖w‖ ≤ R := by
    have := hR hw
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  rw [norm_mul]
  exact mul_le_mul (ha k) (norm_gauss_term_le b w k hw') (norm_nonneg _)
    ((norm_nonneg _).trans (ha k))

/-- Term-by-term differentiation of the Gaussian series, to every order. -/
theorem hasSum_iteratedDeriv_gaussianSeries {b : ℂ} (hu : 0 < b.re) {a : ℤ → ℂ} {M : ℝ}
    (ha : ∀ k, ‖a k‖ ≤ M) (j : ℕ) (z : ℂ) :
    HasSum (fun k : ℤ => a k * ((gaussDerivPoly b j).eval (z - k) *
      Complex.exp (-b * (z - k) ^ 2))) (iteratedDeriv j (gaussianSeries b a) z) := by
  have hsmooth : ∀ (s : Finset ℤ),
      ContDiff ℂ (⊤ : ℕ∞) (fun w : ℂ => ∑ k ∈ s, a k * Complex.exp (-b * (w - k) ^ 2)) :=
    fun s => ContDiff.sum fun k _ => by fun_prop
  have key : ∀ i : ℕ, TendstoLocallyUniformlyOn (fun (s : Finset ℤ) =>
      iteratedDeriv i fun w : ℂ => ∑ k ∈ s, a k * Complex.exp (-b * (w - k) ^ 2))
      (iteratedDeriv i (gaussianSeries b a)) atTop Set.univ := by
    intro i
    induction i with
    | zero =>
      simpa only [iteratedDeriv_zero] using tendstoLocallyUniformlyOn_gaussianSeries hu ha
    | succ i ih =>
      simp only [iteratedDeriv_succ]
      exact ih.deriv (Eventually.of_forall fun s =>
        (ContDiff.differentiable_iteratedDeriv' i ((hsmooth s).of_le le_rfl |>.of_le
          (by exact_mod_cast le_top))).differentiableOn) isOpen_univ
  have h := (key j).tendsto_at (Set.mem_univ z)
  refine h.congr fun s => ?_
  rw [iteratedDeriv_fun_sum fun k _ => by fun_prop]
  exact Finset.sum_congr rfl fun k _ => iteratedDeriv_gauss_term b (a k) j k z

/-- `Q ↦ Q(D)e^{−bz²} / e^{−bz²}`. -/
noncomputable def gaussOp (b : ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  lsum fun k => (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (gaussDerivPoly b k)

theorem gaussOp_apply (b : ℂ) (Q : ℂ[X]) :
    gaussOp b Q = ∑ k ∈ Finset.range (Q.natDegree + 1), Q.coeff k • gaussDerivPoly b k := by
  rw [gaussOp, lsum_apply, sum_over_range]
  · simp
  · simp

theorem gaussOp_monomial (b : ℂ) (n : ℕ) (q : ℂ) :
    gaussOp b (monomial n q) = q • gaussDerivPoly b n := by
  simp [gaussOp, lsum_apply, sum_monomial_index]

theorem coeff_gaussOp_natDegree {b : ℂ} (hb : b ≠ 0) (Q : ℂ[X]) :
    (gaussOp b Q).coeff Q.natDegree = Q.leadingCoeff * (-2 * b) ^ Q.natDegree ∧
      (gaussOp b Q).natDegree ≤ Q.natDegree := by
  constructor
  · rw [gaussOp_apply, finsetSum_coeff, Finset.sum_range_succ,
      Finset.sum_eq_zero fun k hk => ?_, zero_add]
    · have h := gaussDerivPoly_natDegree_leadingCoeff b hb Q.natDegree
      rw [coeff_smul, smul_eq_mul, Q.coeff_natDegree]
      congr 1
      conv_lhs => arg 2; rw [← h.1]
      rw [coeff_natDegree, h.2]
    · rw [coeff_smul, coeff_eq_zero_of_natDegree_lt (p := gaussDerivPoly b k), smul_zero]
      rw [(gaussDerivPoly_natDegree_leadingCoeff b hb k).1]
      exact Finset.mem_range.mp hk
  · rw [gaussOp_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    refine (natDegree_smul_le _ _).trans ?_
    rw [(gaussDerivPoly_natDegree_leadingCoeff b hb k).1]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)

theorem natDegree_gaussOp {b : ℂ} (hb : b ≠ 0) (Q : ℂ[X]) :
    (gaussOp b Q).natDegree = Q.natDegree := by
  obtain ⟨h1, h2⟩ := coeff_gaussOp_natDegree hb Q
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp
  refine le_antisymm h2 (le_natDegree_of_ne_zero ?_)
  rw [h1]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hQ)
    (pow_ne_zero _ (mul_ne_zero (by norm_num) hb))

theorem gaussOp_surj {b : ℂ} (hb : b ≠ 0) (P : ℂ[X]) : ∃ Q, gaussOp b Q = P := by
  induction h : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    have h2 : (-2 * b) ^ n ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num) hb)
    set t : ℂ := P.coeff n / (-2 * b) ^ n with ht
    set R : ℂ[X] := P - gaussOp b (monomial n t) with hR
    have hdeg : R.natDegree ≤ n := by
      refine (natDegree_sub_le _ _).trans (max_le h.le ?_)
      rw [natDegree_gaussOp hb]
      exact natDegree_monomial_le _
    have hcoeff : R.coeff n = 0 := by
      have hg := gaussDerivPoly_natDegree_leadingCoeff b hb n
      have hn : (gaussDerivPoly b n).coeff n = (-2 * b) ^ n := by
        conv_lhs => arg 2; rw [← hg.1]
        rw [coeff_natDegree, hg.2]
      rw [hR, coeff_sub, gaussOp_monomial, coeff_smul, hn, smul_eq_mul, ht,
        div_mul_cancel₀ _ h2, sub_self]
    rcases eq_or_ne R 0 with h0 | h0
    · exact ⟨monomial n t, (sub_eq_zero.mp h0).symm⟩
    have hlt : R.natDegree < n := by
      refine lt_of_le_of_ne hdeg fun he => h0 ?_
      rw [← leadingCoeff_eq_zero, leadingCoeff, he, hcoeff]
    obtain ⟨Q, hQ⟩ := ih _ hlt R rfl
    exact ⟨Q + monomial n t, by rw [map_add, hQ, hR, sub_add_cancel]⟩

/-- `(Q(D)F)(z) = ∑ₖ aₖ (gaussOp b Q)(z − k) e^{−b(z−k)²}`. -/
theorem polyD_gaussianSeries {b : ℂ} (hu : 0 < b.re) {a : ℤ → ℂ} {M : ℝ}
    (ha : ∀ k, ‖a k‖ ≤ M) (Q : ℂ[X]) (z : ℂ) :
    polyD (gaussianSeries b a) z Q =
      ∑' k : ℤ, a k * ((gaussOp b Q).eval (z - k) * Complex.exp (-b * (z - k) ^ 2)) := by
  refine Eq.symm (HasSum.tsum_eq ?_)
  have h := hasSum_sum (s := Finset.range (Q.natDegree + 1)) fun j _ =>
    (hasSum_iteratedDeriv_gaussianSeries hu ha j z).mul_left (Q.coeff j)
  have e : polyD (gaussianSeries b a) z Q =
      ∑ j ∈ Finset.range (Q.natDegree + 1),
        Q.coeff j * iteratedDeriv j (gaussianSeries b a) z := by
    rw [polyD_apply, sum_over_range]
    simp
  rw [e]
  refine h.congr_fun fun k => ?_
  rw [gaussOp_apply, eval_finsetSum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_smul, smul_eq_mul]
  ring

/-- **From a bounded kernel to the Gaussian series** (§3 of the paper). -/
theorem exists_relation_of_kernel {ι : Type} {c : ℂ} (hc : 0 < c.re) {Ps : ι → ℂ[X]}
    {α β x : ℝ} (hβ : 0 < β) {a : ℤ → ℂ} (hk : IsBoundedKernel c Ps α β x a) {d : ℕ}
    (hd : d ∈ degreeSet (Submodule.span ℂ (Set.range Ps))) :
    ∃ Q : ℂ[X], Q ≠ 0 ∧ Q.natDegree = d ∧ ∀ j : ℤ,
      polyD (gaussianSeries (c / (β : ℂ) ^ 2) a) ((β * x : ℝ) + j * ((α * β : ℝ) : ℂ)) Q = 0 := by
  obtain ⟨P, hPmem, hP0, hPd⟩ := hd
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hb : 0 < (c / (β : ℂ) ^ 2).re := by
    rw [← Complex.ofReal_pow, Complex.div_ofReal_re]
    exact div_pos hc (pow_pos hβ 2)
  have hb0 : c / (β : ℂ) ^ 2 ≠ 0 := fun h => by simp [h] at hb
  obtain ⟨Q, hQ⟩ := gaussOp_surj hb0 (P.comp (C (β : ℂ)⁻¹ * X))
  have hdeg : Q.natDegree = d := by
    rw [← natDegree_gaussOp hb0 Q, hQ, natDegree_comp,
      natDegree_C_mul_X _ (inv_ne_zero hβ'), mul_one, hPd]
  have hQ0 : Q ≠ 0 := by
    intro h
    rw [h, map_zero] at hQ
    rcases comp_eq_zero_iff.mp hQ.symm with h1 | ⟨-, h2⟩
    · exact hP0 h1
    · have := congrArg natDegree h2
      rw [natDegree_C_mul_X _ (inv_ne_zero hβ'), natDegree_C] at this
      exact one_ne_zero this
  refine ⟨Q, hQ0, hdeg, fun j => ?_⟩
  obtain ⟨⟨M, hM⟩, h0⟩ := isBoundedKernel_of_span (κ := Unit) hc hβ.ne' hk
    (Qs := fun _ => P) (fun _ => hPmem)
  rw [polyD_gaussianSeries hb hM, hQ, ← h0 () j]
  refine tsum_congr fun k => ?_
  have e1 : (β : ℂ)⁻¹ * ((β * x : ℝ) + j * ((α * β : ℝ) : ℂ) - k) =
      ((x + α * j - k / β : ℝ) : ℂ) := by
    push_cast
    field_simp
  have e2 : -(c / (β : ℂ) ^ 2) * ((β * x : ℝ) + j * ((α * β : ℝ) : ℂ) - k) ^ 2 =
      -c * ((x + α * j - k / β : ℝ) : ℂ) ^ 2 := by
    rw [← e1]
    field_simp
  rw [eval_comp, eval_mul, eval_C, eval_X, e1, e2]
  rfl

end Frames
