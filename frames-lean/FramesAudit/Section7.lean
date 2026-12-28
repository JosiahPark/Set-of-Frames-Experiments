import FramesAudit.IntervalCertificate
import FramesAudit.PositiveExample
import FramesAudit.Inputs

/-!
# §7. A strictly positive quadratic–Gaussian window that is not a frame (conditional)

The example of §7 of the paper: for `λ = λ_±` of `IntervalCertificate.lean`, the window
`g(t) = (t² − λ) e^{−πt²}` generates no frame over `√(3/5) ℤ × √(3/5) ℤ`, of area `3/5`.

Proved here:

* `s7_bounded_kernel`: the sequence with `c_{k+3} = −c_k`, `c_{−k} = c_k` built from a kernel vector
  of `B_2 − αλ B_0` is a nonzero bounded kernel.
* `s7_not_frame`: neither window generates a frame.
* `s7_positive_not_frame`: `g_−` is strictly positive and generates no frame.

The first is proved with no named hypothesis. The frame statements are conditional on
`BoundedKernelCriterion` (Lemma 2.1), which is not proved.

What this file does NOT prove: Lemma 2.1.
-/

namespace Frames

open Polynomial

/-- `(u² − μ) e^{−βu²}`, `β = 5π/3`: the §7 window in the coordinates of the lattice `(3/5)ℤ × ℤ`. -/
noncomputable def s7g (μ u : ℝ) : ℝ := (u ^ 2 - μ) * Real.exp (-(5 * Real.pi / 3) * u ^ 2)

theorem s7g_neg (μ u : ℝ) : s7g μ (-u) = s7g μ u := by simp [s7g]

/-- The coefficients with `c_{k+3} = −c_k` and `(c_0, c_1, c_2) = (v_0, v_1, −v_1)`. -/
noncomputable def s7c (v : Fin 2 → ℝ) (k : ℤ) : ℝ :=
  (-1) ^ (k / 3) * ![v 0, v 1, -v 1] (Fin.ofNat 3 (k % 3).toNat)

theorem s7c_of (v : Fin 2 → ℝ) (q : ℤ) (r : Fin 3) :
    s7c v (r + q * 3) = (-1) ^ q * ![v 0, v 1, -v 1] r := by
  have h1 : ((r : ℕ) + q * 3 : ℤ) / 3 = q := by omega
  have h2 : (((r : ℕ) + q * 3 : ℤ) % 3).toNat = (r : ℕ) := by omega
  have h3 : Fin.ofNat 3 (r : ℕ) = r := by
    ext
    simp
  unfold s7c
  rw [h1, h2, h3]

theorem abs_s7c_le (v : Fin 2 → ℝ) (k : ℤ) : |s7c v k| ≤ |v 0| + |v 1| := by
  unfold s7c
  rw [abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have h0 := abs_nonneg (v 0)
  have h1 := abs_nonneg (v 1)
  generalize Fin.ofNat 3 (k % 3).toNat = r
  fin_cases r <;> simp

theorem s7c_add_three (v : Fin 2 → ℝ) (k : ℤ) : s7c v (k + 3) = -s7c v k := by
  have h1 : (k + 3) / 3 = k / 3 + 1 := by omega
  have h2 : (k + 3) % 3 = k % 3 := by omega
  unfold s7c
  rw [h1, h2, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  ring

theorem s7c_neg (v : Fin 2 → ℝ) (k : ℤ) : s7c v (-k) = s7c v k := by
  obtain ⟨q, r, rfl⟩ : ∃ (q : ℤ) (r : Fin 3), k = r + q * 3 :=
    ⟨k / 3, ⟨(k % 3).toNat, by omega⟩, by simp only; omega⟩
  rw [s7c_of]
  have key : ∀ (a b : ℤ), Even (a - b) → (-1 : ℝ) ^ a = (-1) ^ b := by
    intro a b h
    have : a = b + (a - b) := by ring
    rw [this, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), h.neg_one_zpow, mul_one]
  have k0 : s7c v (-(((0 : Fin 3) : ℕ) + q * 3 : ℤ)) = (-1) ^ q * ![v 0, v 1, -v 1] 0 := by
    have e : -(((0 : Fin 3) : ℕ) + q * 3 : ℤ) = ((0 : Fin 3) : ℕ) + (-q) * 3 := by simp
    rw [e, s7c_of, key (-q) q ⟨-q, by ring⟩]
  have k1 : s7c v (-(((1 : Fin 3) : ℕ) + q * 3 : ℤ)) = (-1) ^ q * ![v 0, v 1, -v 1] 1 := by
    have e : -(((1 : Fin 3) : ℕ) + q * 3 : ℤ) = ((2 : Fin 3) : ℕ) + (-q - 1) * 3 := by
      simp; ring
    rw [e, s7c_of, key (-q - 1) (q + 1) ⟨-q - 1, by ring⟩,
      zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  have k2 : s7c v (-(((2 : Fin 3) : ℕ) + q * 3 : ℤ)) = (-1) ^ q * ![v 0, v 1, -v 1] 2 := by
    have e : -(((2 : Fin 3) : ℕ) + q * 3 : ℤ) = ((1 : Fin 3) : ℕ) + (-q - 1) * 3 := by
      simp; ring
    rw [e, s7c_of, key (-q - 1) (q + 1) ⟨-q - 1, by ring⟩,
      zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  fin_cases r
  exacts [k0, k1, k2]

theorem summable_s7g_shift (μ z : ℝ) : Summable fun k : ℤ => ‖s7g μ (z - k)‖ := by
  have hc : 0 < (((5 * Real.pi / 3 : ℝ)) : ℂ).re := by
    rw [Complex.ofReal_re]; positivity
  have h := summable_norm_polyGauss_shift hc (X ^ 2 - C (μ : ℂ)) (β := 1) one_ne_zero z
  refine h.congr fun k => ?_
  have e : polyGauss (((5 * Real.pi / 3 : ℝ)) : ℂ) (X ^ 2 - C (μ : ℂ)) (z - k / 1) =
      (s7g μ (z - k) : ℂ) := by
    simp only [polyGauss, eval_sub, eval_pow, eval_X, eval_C, s7g, div_one]
    push_cast
    ring_nf
  rw [e, Complex.norm_real]

theorem summable_s7_conv (v : Fin 2 → ℝ) (μ z : ℝ) :
    Summable fun k : ℤ => s7c v k * s7g μ (z - k) := by
  refine Summable.of_norm_bounded ((summable_s7g_shift μ z).mul_left (|v 0| + |v 1|)) fun k => ?_
  rw [norm_mul, Real.norm_eq_abs (s7c v k)]
  exact mul_le_mul_of_nonneg_right (abs_s7c_le v k) (norm_nonneg _)

/-- `Y(z) = ∑ₖ c_k g(z − k)`. -/
noncomputable def s7Y (v : Fin 2 → ℝ) (μ z : ℝ) : ℝ := ∑' k : ℤ, s7c v k * s7g μ (z - k)

theorem s7Y_antiperiodic (v : Fin 2 → ℝ) (μ : ℝ) : Function.Antiperiodic (s7Y v μ) 3 := by
  intro z
  unfold s7Y
  rw [← (Equiv.addRight (3 : ℤ)).tsum_eq, ← tsum_neg]
  refine tsum_congr fun k => ?_
  have e : z + 3 - (((k + 3 : ℤ)) : ℝ) = z - k := by push_cast; ring
  rw [Equiv.coe_addRight, s7c_add_three, e, neg_mul]

theorem s7Y_even (v : Fin 2 → ℝ) (μ z : ℝ) : s7Y v μ (-z) = s7Y v μ z := by
  unfold s7Y
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k => ?_
  have e : -z - (((-k : ℤ)) : ℝ) = -(z - k) := by push_cast; ring
  rw [Equiv.neg_apply, s7c_neg, e, s7g_neg]

/-- The shifted sums `∑_ℓ (−1)^ℓ g(u − 3ℓ)`. -/
noncomputable def s7G (μ u : ℝ) : ℝ := ∑' l : ℤ, (-1) ^ l * s7g μ (u - 3 * l)

theorem s7Term_two_sub (μ u : ℝ) (l : ℤ) :
    (-1) ^ l * s7g μ (u - 3 * l) = s7Term 2 u l - μ * s7Term 0 u l := by
  unfold s7g s7Term
  ring

theorem summable_s7G (μ u : ℝ) : Summable fun l : ℤ => (-1) ^ l * s7g μ (u - 3 * l) := by
  simp only [s7Term_two_sub]
  exact (summable_s7Term 2 u).sub ((summable_s7Term 0 u).mul_left μ)

theorem s7G_eq (μ u : ℝ) : s7G μ u = s7Sum 2 u - μ * s7Sum 0 u := by
  unfold s7G s7Sum
  rw [← tsum_mul_left, ← (summable_s7Term 2 u).tsum_sub ((summable_s7Term 0 u).mul_left μ)]
  exact tsum_congr (s7Term_two_sub μ u)

theorem s7Y_eq (v : Fin 2 → ℝ) (μ z : ℝ) :
    s7Y v μ z = v 0 * s7G μ z + v 1 * (s7G μ (z - 1) - s7G μ (z - 2)) := by
  set f : ℤ → ℝ := fun k => s7c v k * s7g μ (z - k) with hf
  set e : Fin 3 × ℤ ≃ ℤ := (Equiv.prodComm _ _).trans (Int.divModEquiv 3).symm with he
  have hsum : Summable (f ∘ e) := e.summable_iff.mpr (summable_s7_conv v μ z)
  have hterm : ∀ (r : Fin 3) (q : ℤ), f (e (r, q)) =
      ![v 0, v 1, -v 1] r * ((-1) ^ q * s7g μ ((z - (r : ℕ)) - 3 * q)) := by
    intro r q
    have hk : e (r, q) = (r : ℕ) + q * 3 := by
      simp [he, Int.divModEquiv, add_comm]
    have hz : z - (((r : ℕ) + q * 3 : ℤ) : ℝ) = (z - (r : ℕ)) - 3 * q := by push_cast; ring
    simp only [hf]
    rw [hk, s7c_of, hz]
    ring
  have h1 : s7Y v μ z = ∑ r : Fin 3, ![v 0, v 1, -v 1] r * s7G μ (z - (r : ℕ)) := by
    rw [show s7Y v μ z = ∑' k, f k from rfl, ← e.tsum_eq]
    change ∑' p, (f ∘ e) p = _
    rw [hsum.tsum_prod, tsum_fintype]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [s7G, ← tsum_mul_left]
    exact tsum_congr fun q => hterm r q
  rw [h1, Fin.sum_univ_three]
  simp
  ring

/-- The nonzero bounded kernel of §7: `Y` vanishes on `3/10 + (3/5)ℤ`. -/
theorem s7_bounded_kernel {lam : ℝ} (h : lam = s7LambdaMinus ∨ lam = s7LambdaPlus) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ ∀ j : ℤ, s7Y v (3 / 5 * lam) (3 / 10 + 3 / 5 * j) = 0 := by
  set μ : ℝ := 3 / 5 * lam with hμ
  obtain ⟨v, hv, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (s7_det_eq_zero h)
  refine ⟨v, hv, fun j => ?_⟩
  have row0 := congrFun hker 0
  have row1 := congrFun hker 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Pi.zero_apply, ← hμ] at row0 row1
  have b0 : s7Y v μ (3 / 10) = 0 := by
    have e1 : (3 / 10 : ℝ) - 1 = -7 / 10 := by norm_num
    have e2 : (3 / 10 : ℝ) - 2 = -17 / 10 := by norm_num
    rw [s7Y_eq, e1, e2]
    simp only [s7G_eq]
    simp [s7B] at row0
    linear_combination row0
  have b1 : s7Y v μ (9 / 10) = 0 := by
    have e1 : (9 / 10 : ℝ) - 1 = -1 / 10 := by norm_num
    have e2 : (9 / 10 : ℝ) - 2 = -11 / 10 := by norm_num
    rw [s7Y_eq, e1, e2]
    simp only [s7G_eq]
    simp [s7B] at row1
    linear_combination row1
  have hA := s7Y_antiperiodic v μ
  -- `Y(z − 3) = −Y(z)`, and `Y` is even
  have refl : ∀ z : ℝ, s7Y v μ (3 - z) = -s7Y v μ z := by
    intro z
    rw [show 3 - z = -z + 3 by ring, hA, s7Y_even]
  have base : ∀ s : Fin 5, s7Y v μ (3 / 10 + 3 / 5 * (s : ℕ)) = 0 := by
    intro s
    fin_cases s
    · simpa using b0
    · show s7Y v μ (3 / 10 + 3 / 5 * (1 : ℕ)) = 0
      rw [show (3 / 10 + 3 / 5 * (1 : ℕ) : ℝ) = 9 / 10 by norm_num]
      exact b1
    · show s7Y v μ (3 / 10 + 3 / 5 * (2 : ℕ)) = 0
      have h := refl (3 / 2)
      rw [show (3 : ℝ) - 3 / 2 = 3 / 2 by norm_num] at h
      rw [show (3 / 10 + 3 / 5 * (2 : ℕ) : ℝ) = 3 / 2 by norm_num]
      linarith
    · show s7Y v μ (3 / 10 + 3 / 5 * (3 : ℕ)) = 0
      have h := refl (9 / 10)
      rw [show (3 : ℝ) - 9 / 10 = 3 / 10 + 3 / 5 * (3 : ℕ) by norm_num, b1, neg_zero] at h
      exact h
    · show s7Y v μ (3 / 10 + 3 / 5 * (4 : ℕ)) = 0
      have h := refl (3 / 10)
      rw [show (3 : ℝ) - 3 / 10 = 3 / 10 + 3 / 5 * (4 : ℕ) by norm_num, b0, neg_zero] at h
      exact h
  obtain ⟨n, s, rfl⟩ : ∃ (n : ℤ) (s : Fin 5), j = (s : ℕ) + n * 5 :=
    ⟨j / 5, ⟨(j % 5).toNat, by omega⟩, by simp only; omega⟩
  have e : (3 / 10 + 3 / 5 * ((((s : ℕ) : ℤ) + n * 5 : ℤ) : ℝ)) =
      (3 / 10 + 3 / 5 * (s : ℕ)) + n * 3 := by push_cast; ring
  rw [e, hA.add_int_mul_eq, base s, mul_zero]

/-- **§7**: neither `(t² − λ_±) e^{−πt²}` generates a frame at area `3/5` (conditional on
Lemma 2.1). -/
theorem s7_not_frame (hBK : BoundedKernelCriterion) {lam : ℝ}
    (h : lam = s7LambdaMinus ∨ lam = s7LambdaPlus) (hr : Real.sqrt (3 / 5) ≠ 0) :
    ¬ IsFrame (fun _ : Unit => polyGauss (Real.pi : ℂ) (X ^ 2 - C (lam : ℂ)))
      (Lattice.rect (Real.sqrt (3 / 5)) (Real.sqrt (3 / 5)) hr hr) := by
  intro hfr
  set r : ℝ := Real.sqrt (3 / 5) with hrdef
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : r ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have hc : 0 < ((Real.pi : ℂ)).re := by simpa using Real.pi_pos
  have hP : (X ^ 2 - C (lam : ℂ) : ℂ[X]) ≠ 0 := by
    intro h0
    have := congrArg natDegree h0
    rw [natDegree_X_pow_sub_C, natDegree_zero] at this
    exact two_ne_zero this
  obtain ⟨v, hv, hY⟩ := s7_bounded_kernel h
  have hker := (hBK Unit (Real.pi : ℂ) hc (fun _ => X ^ 2 - C (lam : ℂ)) ⟨(), hP⟩ r r hr0 hr0).mp
    hfr ((3 / 10) / r) (fun k => (s7c v k : ℂ)) ?_
  · apply hv
    have h0 := congrFun hker 0
    have h1 := congrFun hker 1
    have e0 := s7c_of v 0 0
    have e1 := s7c_of v 0 1
    simp at e0 e1 h0 h1
    rw [e0] at h0
    rw [e1] at h1
    funext i
    fin_cases i
    · exact h0
    · exact h1
  refine ⟨⟨|v 0| + |v 1|, fun k => ?_⟩, fun _ j => ?_⟩
  · rw [Complex.norm_real]
    exact abs_s7c_le v k
  have hterm : ∀ k : ℤ, (s7c v k : ℂ) *
      polyGauss (Real.pi : ℂ) (X ^ 2 - C (lam : ℂ)) ((3 / 10) / r + r * j - k / r) =
      ((5 / 3 * (s7c v k * s7g (3 / 5 * lam) (3 / 10 + 3 / 5 * j - k)) : ℝ) : ℂ) := by
    intro k
    set u : ℝ := 3 / 10 + 3 / 5 * j - k with hu
    have harg : (3 / 10) / r + r * j - k / r = u / r := by
      rw [hu, ← hr2]
      field_simp
    have hsq : (u / r) ^ 2 = 5 / 3 * u ^ 2 := by
      rw [div_pow, hr2]; ring
    have hexp : -(Real.pi : ℂ) * ((u / r : ℝ) : ℂ) ^ 2 =
        ((-(5 * Real.pi / 3) * u ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, hsq]
      push_cast
      ring
    have hpoly : ((u / r : ℝ) : ℂ) ^ 2 - (lam : ℂ) = ((5 / 3 * (u ^ 2 - 3 / 5 * lam) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, hsq]
      push_cast
      ring
    rw [harg]
    simp only [polyGauss, eval_sub, eval_pow, eval_X, eval_C]
    rw [hexp, hpoly, s7g, ← Complex.ofReal_exp]
    push_cast
    ring
  rw [tsum_congr hterm, ← Complex.ofReal_tsum, tsum_mul_left]
  have := hY j
  unfold s7Y at this
  rw [this, mul_zero, Complex.ofReal_zero]

/-- **§7**: a strictly positive window that generates no frame at area `3/5` (conditional on
Lemma 2.1). -/
theorem s7_positive_not_frame (hBK : BoundedKernelCriterion) (hr : Real.sqrt (3 / 5) ≠ 0) :
    (∀ t : ℝ, 0 < quadGauss s7LambdaMinus t) ∧
      ¬ IsFrame (fun _ : Unit => polyGauss (Real.pi : ℂ) (X ^ 2 - C (s7LambdaMinus : ℂ)))
        (Lattice.rect (Real.sqrt (3 / 5)) (Real.sqrt (3 / 5)) hr hr) :=
  ⟨quadGauss_pos (s7LambdaMinus_mem.2.trans (by norm_num)), s7_not_frame hBK (Or.inl rfl) hr⟩

end Frames
