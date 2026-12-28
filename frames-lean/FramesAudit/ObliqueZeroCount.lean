import FramesAudit.LatticeLogSum
import FramesAudit.CircleAverageBound

/-!
# E6c. Lemma 3.2, the oblique zero count

Roadmap item E6c. Lemma 3.2 of the paper: let `H ≠ 0` be entire with
`‖H(t + is)‖ ≤ C (1 + |s|)^M e^{Lγs²}`, where `γ > 0` and `L ≥ 0`, and suppose `H` has zeros of
order at least `m` at every point of `x + αℤ + τℤ`, where `α > 0` and `ℑτ = π/γ`. Then `m ≤ Lα`.

Proved here:

* `sum_le_finsum_divisor`: in Jensen's formula, the sum of the divisor terms is at least `m` times
  the lattice log-sum.
* `oblique_zero_count`: Lemma 3.2.

The proof takes `c` with `H c ≠ 0`, applies Mathlib's Jensen formula on the disc of radius `R`
about `c`, uses E6a below and E6b above, and lets `R → ∞`.

What this file does NOT prove: anything about the Wronskian `W_N`, the key inequality (F1b) or a
frame statement.
-/

namespace Frames

open MeasureTheory Real Metric MeromorphicOn

/-- The divisor terms of Jensen's formula dominate `m` times the lattice log-sum. -/
theorem sum_le_finsum_divisor {H : ℂ → ℂ} (hH : Differentiable ℂ H) {c : ℂ} (hc : H c ≠ 0)
    (x : ℂ) {α : ℝ} (hα : 0 < α) {τ : ℂ} (hτ : 0 < τ.im) {m : ℕ}
    (hzero : ∀ p, (m : ℕ∞) ≤ analyticOrderAt H (latticePt x α τ p))
    (hcΓ : ∀ p, latticePt x α τ p ≠ c) {R : ℝ} (hR : 0 < R) :
    m * ∑ p ∈ latticeBall x α τ c R, Real.log (R / ‖latticePt x α τ p - c‖) ≤
      ∑ᶠ u, divisor H (closedBall c |R|) u * Real.log (R * ‖c - u‖⁻¹) := by
  classical
  have han : AnalyticOnNhd ℂ H (closedBall c |R|) := fun z _ => hH.analyticAt z
  set f : ℂ → ℝ := fun u => divisor H (closedBall c |R|) u * Real.log (R * ‖c - u‖⁻¹) with hf
  have hfin : (Function.support f).Finite := by
    refine Set.Finite.subset ((divisor H (closedBall c |R|)).finiteSupport
      (isCompact_closedBall c |R|)) fun u hu => ?_
    rw [Function.mem_support]
    intro h0
    exact hu (by simp [hf, h0])
  have hnonneg : ∀ u, 0 ≤ f u := by
    intro u
    by_cases hu : u ∈ closedBall c |R|
    · have hd : (0 : ℝ) ≤ divisor H (closedBall c |R|) u := by
        exact_mod_cast han.divisor_nonneg u
      rcases eq_or_ne u c with rfl | huc
      · simp [hf]
      refine mul_nonneg hd (Real.log_nonneg ?_)
      have hpos : 0 < ‖c - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huc.symm)
      rw [← div_eq_mul_inv, one_le_div hpos, ← dist_eq_norm, dist_comm]
      simpa [abs_of_pos hR] using hu
    · simp [hf, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  set I : Finset ℂ := (latticeBall x α τ c R).image (latticePt x α τ) with hI
  set T : Finset ℂ := I ∪ hfin.toFinset with hT
  have hsum : ∑ᶠ u, f u = ∑ u ∈ T, f u :=
    finsum_eq_sum_of_support_subset f fun u hu => by
      rw [hT, Finset.coe_union, Set.Finite.coe_toFinset]
      exact Or.inr hu
  rw [hsum, Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (show I ⊆ T from Finset.subset_union_left) fun u _ _ => hnonneg u)
  rw [hI, Finset.sum_image (latticePt_injective x hα hτ).injOn]
  refine Finset.sum_le_sum fun p hp => ?_
  set u := latticePt x α τ p with hu
  have huR : ‖u - c‖ ≤ R := (mem_latticeBall x hα hτ c R p).mp hp
  have humem : u ∈ closedBall c |R| := by
    rw [mem_closedBall, dist_eq_norm, abs_of_pos hR]; exact huR
  have hpos : 0 < ‖u - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hcΓ p))
  have hlog : Real.log (R / ‖u - c‖) = Real.log (R * ‖c - u‖⁻¹) := by
    rw [norm_sub_rev, div_eq_mul_inv]
  have hlog0 : 0 ≤ Real.log (R / ‖u - c‖) := Real.log_nonneg ((one_le_div hpos).mpr huR)
  have htop : analyticOrderAt H u ≠ ⊤ := by
    intro h
    have h0 : H =ᶠ[nhds u] 0 := analyticOrderAt_eq_top.mp h
    have han' : AnalyticOnNhd ℂ H Set.univ := fun z _ => hH.analyticAt z
    exact hc (han'.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ u) h0 (Set.mem_univ c))
  have hdiv : (m : ℝ) ≤ divisor H (closedBall c |R|) u := by
    rw [han.divisor_apply humem]
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
    have hmn : m ≤ n := by
      have := hzero p
      rw [← hu, ← hn] at this
      exact ENat.natCast_le_natCast.mp this
    rw [← hn]
    change (m : ℝ) ≤ ((n : ℤ) : ℝ)
    exact_mod_cast hmn
  show (m : ℝ) * Real.log (R / ‖u - c‖) ≤
    (divisor H (closedBall c |R|) u : ℝ) * Real.log (R * ‖c - u‖⁻¹)
  rw [← hlog]
  exact mul_le_mul_of_nonneg_right hdiv hlog0

/-- **Lemma 3.2 (oblique zero count).** -/
theorem oblique_zero_count {H : ℂ → ℂ} (hH : Differentiable ℂ H) (hne : ∃ z, H z ≠ 0)
    {C γ L : ℝ} {M : ℕ} (hγ : 0 < γ) (hL : 0 ≤ L)
    (hbound : ∀ t s : ℝ,
      ‖H ((t : ℂ) + Complex.I * s)‖ ≤ C * (1 + |s|) ^ M * Real.exp (L * γ * s ^ 2))
    (x : ℂ) {α : ℝ} (hα : 0 < α) {τ : ℂ} (hτ : τ.im = π / γ) {m : ℕ}
    (hzero : ∀ p, (m : ℕ∞) ≤ analyticOrderAt H (latticePt x α τ p)) :
    (m : ℝ) ≤ L * α := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simpa using mul_nonneg hL hα.le
  have hτ0 : 0 < τ.im := by rw [hτ]; positivity
  obtain ⟨c, hc⟩ := hne
  have hcΓ : ∀ p, latticePt x α τ p ≠ c := by
    intro p hp
    have h1 := hzero p
    rw [hp, (hH.analyticAt c).analyticOrderAt_eq_zero.mpr hc] at h1
    have : (m : ℕ∞) = 0 := le_antisymm h1 zero_le
    exact hm.ne' (by exact_mod_cast this)
  set C' : ℝ := max C 1 with hC'
  have hbound' : ∀ t s : ℝ,
      ‖H ((t : ℂ) + Complex.I * s)‖ ≤ C' * (1 + |s|) ^ M * Real.exp (L * γ * s ^ 2) :=
    fun t s => (hbound t s).trans (by
      gcongr
      exact le_max_left _ _)
  set K : ℝ := Real.log C' + M * (1 + Real.log (1 + |c.im|)) + L * γ * c.im ^ 2 with hK
  have hK0 : 0 ≤ K := by
    have h1 : 0 ≤ Real.log C' := Real.log_nonneg (le_max_right _ _)
    have h2 : 0 ≤ Real.log (1 + |c.im|) := Real.log_nonneg (by linarith [abs_nonneg c.im])
    positivity
  set B : ℝ := 2 * π * (α + ‖τ‖) / (α * τ.im) with hB
  set a : ℝ := m * γ / (2 * α) - L * γ / 2 with ha
  set b : ℝ := m * B + K with hb
  set d : ℝ := K - Real.log ‖H c‖ with hd
  have hquad : ∀ R : ℝ, 0 < R → a * R ^ 2 ≤ b * R + d := by
    intro R hR
    have hJ := AnalyticOnNhd.circleAverage_log_norm (c := c) (R := R) (f := H) hR.ne'
      (fun z _ => hH.analyticAt z) hc
    have hup := circleAverage_log_norm_le hH (le_max_right C 1) (mul_nonneg hL hγ.le) hbound' c
      hR.le
    rw [← hC', ← hK] at hup
    have h1 := sum_le_finsum_divisor hH hc x hα hτ0 hzero hcΓ hR
    have h2 := mul_le_mul_of_nonneg_left
      (sum_log_latticeBall_ge x hα hτ0 c hcΓ hR.le) (Nat.cast_nonneg (α := ℝ) m)
    rw [← hB] at h2
    have h3 : Real.log (1 + R) ≤ R := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + R by linarith)
      linarith
    have h4 := mul_le_mul_of_nonneg_left (add_le_add_right h3 1) hK0
    have e : (m : ℝ) * (π * R ^ 2 / (2 * (α * τ.im)) - B * R) =
        m * γ / (2 * α) * R ^ 2 - m * B * R := by
      rw [hτ]
      have := Real.pi_ne_zero
      field_simp
    rw [e] at h2
    have e2 : a * R ^ 2 = m * γ / (2 * α) * R ^ 2 - L * γ * R ^ 2 / 2 := by rw [ha]; ring
    have e3 : b * R + d = m * B * R + K * (1 + R) - Real.log ‖H c‖ := by rw [hb, hd]; ring
    linarith
  have ha0 : a ≤ 0 := by
    by_contra h
    rw [not_le] at h
    set R : ℝ := (|b| + |d|) / a + 1 with hR
    have hR1 : 1 ≤ R := by
      have : 0 ≤ (|b| + |d|) / a := by positivity
      linarith
    have haR : a * R = |b| + |d| + a := by
      rw [hR]; field_simp
    have h5 := hquad R (lt_of_lt_of_le one_pos hR1)
    have h6 : a * R ^ 2 = (|b| + |d| + a) * R := by rw [← haR]; ring
    nlinarith [le_abs_self b, le_abs_self d, abs_nonneg b, abs_nonneg d,
      mul_le_mul_of_nonneg_right (le_abs_self b) (le_trans zero_le_one hR1),
      mul_le_mul_of_nonneg_left hR1 (abs_nonneg d), mul_pos h (lt_of_lt_of_le one_pos hR1)]
  have h7 : (m : ℝ) * γ / (2 * α) ≤ L * γ / 2 := by rw [ha] at ha0; linarith
  rw [div_le_iff₀ (by positivity)] at h7
  have h8 : (m : ℝ) * γ ≤ L * α * γ := by linarith
  exact le_of_mul_le_mul_right h8 hγ

end Frames
