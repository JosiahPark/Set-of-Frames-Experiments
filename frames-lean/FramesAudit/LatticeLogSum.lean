import Mathlib

/-!
# E6a. The lattice log-sum

Roadmap item E6a, the first step of Lemma 3.2 of the paper. Let `α > 0`, `ℑτ > 0` and
`Γ = x + αℤ + τℤ`, with cell area `A = α ℑτ`.

Proved here:

* `latticePt_injective`: distinct index pairs give distinct points of `Γ`.
* `finite_latticeIdx`: only finitely many points of `Γ` lie within distance `R` of `c`.
* `card_latticeBall_ge`: there are at least `π (t − D)² / A` of them within distance `t ≥ D`,
  where `D = α + ‖τ‖`.
* `sum_log_latticeBall_ge`: for `c ∉ Γ` and `R ≥ 0`,
  `∑_{u ∈ Γ, ‖u − c‖ ≤ R} log (R / ‖u − c‖) ≥ π R² / (2A) − (2πD / A) R`.
* `exists_lattice_log_sum`: the same in the roadmap's form, with an error `K (1 + R)` where `K`
  depends only on `α` and `τ`.

The proof writes `log (R / d) = ∫_d^R dt / t` and integrates the point count from `D` to `R`.

What this file does NOT prove: the bound for the circle average of `log ‖H‖` (E6b) or the zero
count of Lemma 3.2 (E6c).
-/

namespace Frames

open MeasureTheory Set
open scoped Real

/-- The point `x + mα + nτ` of the lattice with index `p = (m, n)`. -/
noncomputable def latticePt (x : ℂ) (α : ℝ) (τ : ℂ) (p : ℤ × ℤ) : ℂ :=
  x + (p.1 : ℂ) * α + (p.2 : ℂ) * τ

theorem latticePt_re (x : ℂ) (α : ℝ) (τ : ℂ) (p : ℤ × ℤ) :
    (latticePt x α τ p).re = x.re + p.1 * α + p.2 * τ.re := by
  simp [latticePt]

theorem latticePt_im (x : ℂ) (α : ℝ) (τ : ℂ) (p : ℤ × ℤ) :
    (latticePt x α τ p).im = x.im + p.2 * τ.im := by
  simp [latticePt]

theorem latticePt_injective (x : ℂ) {α : ℝ} (hα : 0 < α) {τ : ℂ} (hτ : 0 < τ.im) :
    Function.Injective (latticePt x α τ) := by
  intro p q h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  rw [latticePt_im, latticePt_im] at him
  rw [latticePt_re, latticePt_re] at hre
  have h2 : (p.2 : ℝ) = q.2 := mul_right_cancel₀ hτ.ne' (by linarith)
  rw [h2] at hre
  have h1 : (p.1 : ℝ) = q.1 := mul_right_cancel₀ hα.ne' (by linarith)
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem finite_latticeIdx (x : ℂ) {α : ℝ} (hα : 0 < α) {τ : ℂ} (hτ : 0 < τ.im) (c : ℂ) (R : ℝ) :
    {p : ℤ × ℤ | ‖latticePt x α τ p - c‖ ≤ R}.Finite := by
  set N : ℝ := (R + |x.im - c.im|) / τ.im with hN
  set M : ℝ := (R + |x.re - c.re| + N * |τ.re|) / α with hM
  refine Set.Finite.subset ((Set.finite_Icc (⌊-M⌋) ⌈M⌉).prod (Set.finite_Icc (⌊-N⌋) ⌈N⌉)) ?_
  intro p hp
  have hp' : ‖latticePt x α τ p - c‖ ≤ R := hp
  have him : |x.im + p.2 * τ.im - c.im| ≤ R := by
    have := (Complex.abs_im_le_norm (latticePt x α τ p - c)).trans hp'
    rwa [Complex.sub_im, latticePt_im] at this
  have hre : |x.re + p.1 * α + p.2 * τ.re - c.re| ≤ R := by
    have := (Complex.abs_re_le_norm (latticePt x α τ p - c)).trans hp'
    rwa [Complex.sub_re, latticePt_re] at this
  have h2 : |(p.2 : ℝ)| ≤ N := by
    rw [hN, le_div_iff₀ hτ]
    have e : |(p.2 : ℝ)| * τ.im = |(x.im + p.2 * τ.im - c.im) - (x.im - c.im)| := by
      rw [show (x.im + p.2 * τ.im - c.im) - (x.im - c.im) = p.2 * τ.im by ring, abs_mul,
        abs_of_pos hτ]
    rw [e]
    exact (abs_sub _ _).trans (by linarith)
  have h1 : |(p.1 : ℝ)| ≤ M := by
    rw [hM, le_div_iff₀ hα]
    have e : |(p.1 : ℝ)| * α =
        |(x.re + p.1 * α + p.2 * τ.re - c.re) - (x.re - c.re) - p.2 * τ.re| := by
      rw [show (x.re + p.1 * α + p.2 * τ.re - c.re) - (x.re - c.re) - p.2 * τ.re = p.1 * α by ring,
        abs_mul, abs_of_pos hα]
    have h3 : |(p.2 : ℝ) * τ.re| ≤ N * |τ.re| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    have h4 := abs_sub (x.re + p.1 * α + p.2 * τ.re - c.re) (x.re - c.re)
    have h5 := abs_sub ((x.re + p.1 * α + p.2 * τ.re - c.re) - (x.re - c.re)) (p.2 * τ.re)
    rw [e]
    linarith
  have key : ∀ (k : ℤ) (B : ℝ), |(k : ℝ)| ≤ B → k ∈ Set.Icc ⌊-B⌋ ⌈B⌉ := by
    intro k B hk
    obtain ⟨ha, hb⟩ := abs_le.mp hk
    constructor
    · exact_mod_cast (Int.floor_le (-B)).trans ha
    · exact_mod_cast hb.trans (Int.le_ceil B)
  exact Set.mk_mem_prod (key _ _ h1) (key _ _ h2)

/-- The indices of the lattice points within distance `R` of `c` (empty if there are infinitely
many, which does not happen for `α > 0`, `ℑτ > 0`). -/
noncomputable def latticeBall (x : ℂ) (α : ℝ) (τ c : ℂ) (R : ℝ) : Finset (ℤ × ℤ) :=
  open Classical in
  if h : {p : ℤ × ℤ | ‖latticePt x α τ p - c‖ ≤ R}.Finite then h.toFinset else ∅

theorem mem_latticeBall (x : ℂ) {α : ℝ} (hα : 0 < α) {τ : ℂ} (hτ : 0 < τ.im) (c : ℂ) (R : ℝ)
    (p : ℤ × ℤ) : p ∈ latticeBall x α τ c R ↔ ‖latticePt x α τ p - c‖ ≤ R := by
  rw [latticeBall, dite_eq_left (finite_latticeIdx x hα hτ c R), Set.Finite.mem_toFinset]
  rfl

/-- The real-linear map `(a, b) ↦ aα + bτ`, with `ℂ` as the source. -/
noncomputable def cellMap (α : ℝ) (τ : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  (Complex.reLm.smulRight (α : ℂ)) + (Complex.imLm.smulRight τ)

theorem cellMap_apply (α : ℝ) (τ z : ℂ) : cellMap α τ z = z.re * α + z.im * τ := by
  simp [cellMap, Complex.real_smul]

theorem det_cellMap (α : ℝ) (τ : ℂ) : LinearMap.det (cellMap α τ) = α * τ.im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, cellMap_apply]

/-- The half-open unit square in `ℂ`. -/
def unitSquare : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (Ico 0 1 ×ˢ Ico 0 1)

theorem volume_unitSquare : volume unitSquare = 1 := by
  rw [unitSquare, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod]
  simp

theorem volume_cell {α : ℝ} (hα : 0 < α) {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) :
    volume ((fun w => u + w) '' (cellMap α τ '' unitSquare)) = ENNReal.ofReal (α * τ.im) := by
  rw [Set.image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, det_cellMap,
    volume_unitSquare, mul_one, abs_of_pos (mul_pos hα hτ)]

/-- The translates of the cell by the lattice points in a ball of radius `t` cover the ball of
radius `t − (α + ‖τ‖)`. -/
theorem ball_subset_cells (x : ℂ) {α : ℝ} (hα : 0 < α) {τ : ℂ} (hτ : 0 < τ.im) (c : ℂ) (t : ℝ) :
    Metric.closedBall c (t - (α + ‖τ‖)) ⊆
      ⋃ p ∈ latticeBall x α τ c t,
        (fun w => latticePt x α τ p + w) '' (cellMap α τ '' unitSquare) := by
  intro z hz
  set b : ℝ := (z - x).im / τ.im with hb
  set a : ℝ := ((z - x).re - b * τ.re) / α with ha
  set p : ℤ × ℤ := (⌊a⌋, ⌊b⌋) with hp
  set s : ℂ := ⟨Int.fract a, Int.fract b⟩ with hs
  have hbτ : b * τ.im = (z - x).im := by rw [hb]; exact div_mul_cancel₀ _ hτ.ne'
  have haα : a * α = (z - x).re - b * τ.re := by rw [ha]; exact div_mul_cancel₀ _ hα.ne'
  have hz' : z = latticePt x α τ p + cellMap α τ s := by
    have ea : (⌊a⌋ : ℝ) + Int.fract a = a := Int.floor_add_fract a
    have eb : (⌊b⌋ : ℝ) + Int.fract b = b := Int.floor_add_fract b
    rw [cellMap_apply]
    apply Complex.ext
    · simp only [Complex.add_re, latticePt_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, zero_mul, hp, hs]
      rw [Complex.sub_re] at haα
      linear_combination -haα - α * ea - τ.re * eb
    · simp only [Complex.add_im, latticePt_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add, hp, hs]
      rw [Complex.sub_im] at hbτ
      linear_combination -hbτ - τ.im * eb
  have hsq : s ∈ unitSquare :=
    Set.mk_mem_prod ⟨Int.fract_nonneg a, Int.fract_lt_one a⟩
      ⟨Int.fract_nonneg b, Int.fract_lt_one b⟩
  have hnorm : ‖cellMap α τ s‖ ≤ α + ‖τ‖ := by
    rw [cellMap_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hα.le]
    have h1 : ‖s.re‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (Int.fract_nonneg a)]; exact (Int.fract_lt_one a).le
    have h2 : ‖s.im‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (Int.fract_nonneg b)]; exact (Int.fract_lt_one b).le
    exact add_le_add (mul_le_of_le_one_left hα.le h1) (mul_le_of_le_one_left (norm_nonneg _) h2)
  have hmem : p ∈ latticeBall x α τ c t := by
    rw [mem_latticeBall x hα hτ]
    have e : latticePt x α τ p - c = (z - c) - cellMap α τ s := by rw [hz']; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h3 : ‖z - c‖ ≤ t - (α + ‖τ‖) := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
    linarith
  exact Set.mem_biUnion hmem ⟨cellMap α τ s, ⟨s, hsq, rfl⟩, hz'.symm⟩

theorem card_latticeBall_ge (x : ℂ) {α : ℝ} (hα : 0 < α) {τ : ℂ} (hτ : 0 < τ.im) (c : ℂ) {t : ℝ}
    (ht : α + ‖τ‖ ≤ t) :
    π * (t - (α + ‖τ‖)) ^ 2 / (α * τ.im) ≤ (latticeBall x α τ c t).card := by
  have hA : 0 < α * τ.im := mul_pos hα hτ
  have h1 := (measure_mono (μ := volume) (ball_subset_cells x hα hτ c t)).trans
    (measure_biUnion_finset_le _ _)
  simp only [volume_cell hα hτ, Finset.sum_const, nsmul_eq_mul, Complex.volume_closedBall] at h1
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    ENNReal.ofReal_ne_top) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht), ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hA.le, ENNReal.coe_toReal, NNReal.coe_real_pi] at h2
  rw [div_le_iff₀ hA, mul_comm π]
  exact h2

/-- `∫_D^R 1_{[m, ∞)}(t) dt / t ≤ log (R / m)`. -/
theorem setIntegral_indicator_inv_le {D R m : ℝ} (hm : 0 < m) (hmR : m ≤ R) :
    ∫ t in Ioc D R, (Ici m).indicator (fun t : ℝ => t⁻¹) t ≤ Real.log (R / m) := by
  have hint : IntegrableOn (fun t : ℝ => t⁻¹) (Icc m R) :=
    (continuousOn_inv₀.mono fun t ht => (hm.trans_le ht.1).ne').integrableOn_Icc
  rw [setIntegral_indicator measurableSet_Ici]
  have h1 : ∫ t in Ioc D R ∩ Ici m, t⁻¹ ≤ ∫ t in Icc m R, t⁻¹ := by
    refine setIntegral_mono_set hint ?_ ?_
    · exact (ae_restrict_iff' measurableSet_Icc).mpr <| Filter.Eventually.of_forall
        fun t ht => inv_nonneg.mpr (hm.le.trans ht.1)
    · exact Filter.Eventually.of_forall fun t (ht : t ∈ Ioc D R ∩ Ici m) => ⟨ht.2, ht.1.2⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hmR,
    integral_inv_of_pos hm (hm.trans_le hmR)] at h1
  exact h1

/-- **The lattice log-sum.** -/
theorem sum_log_latticeBall_ge (x : ℂ) {α : ℝ} (hα : 0 < α) {τ : ℂ} (hτ : 0 < τ.im) (c : ℂ)
    (hc : ∀ p, latticePt x α τ p ≠ c) {R : ℝ} (hR : 0 ≤ R) :
    π * R ^ 2 / (2 * (α * τ.im)) - 2 * π * (α + ‖τ‖) / (α * τ.im) * R ≤
      ∑ p ∈ latticeBall x α τ c R, Real.log (R / ‖latticePt x α τ p - c‖) := by
  set D : ℝ := α + ‖τ‖ with hDdef
  set A : ℝ := α * τ.im with hAdef
  have hA : 0 < A := mul_pos hα hτ
  have hD : 0 < D := add_pos_of_pos_of_nonneg hα (norm_nonneg _)
  set d : ℤ × ℤ → ℝ := fun p => ‖latticePt x α τ p - c‖ with hd
  have hdpos : ∀ p, 0 < d p := fun p => norm_pos_iff.mpr (sub_ne_zero.mpr (hc p))
  have hdR : ∀ p ∈ latticeBall x α τ c R, d p ≤ R := fun p hp =>
    (mem_latticeBall x hα hτ c R p).mp hp
  rcases le_or_gt R D with hRD | hDR
  · have h0 : 0 ≤ ∑ p ∈ latticeBall x α τ c R, Real.log (R / d p) :=
      Finset.sum_nonneg fun p hp =>
        Real.log_nonneg ((one_le_div (hdpos p)).mpr (hdR p hp))
    refine le_trans ?_ h0
    have e : π * R ^ 2 / (2 * A) - 2 * π * D / A * R = π * R * (R - 4 * D) / (2 * A) := by
      field_simp
      ring
    rw [e]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg Real.pi_pos.le hR) (by linarith)
  · set g : ℤ × ℤ → ℝ → ℝ := fun p => (Ici (max (d p) D)).indicator (fun t : ℝ => t⁻¹) with hg
    have hinv : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc D R) :=
      ((continuousOn_inv₀.mono fun t (ht : t ∈ Icc D R) =>
        (hD.trans_le ht.1).ne').integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hgint : ∀ p, IntegrableOn (g p) (Ioc D R) := fun p => hinv.indicator measurableSet_Ici
    have hsum : ∑ p ∈ latticeBall x α τ c R, ∫ t in Ioc D R, g p t ≤
        ∑ p ∈ latticeBall x α τ c R, Real.log (R / d p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hm : 0 < max (d p) D := lt_max_of_lt_right hD
      refine (setIntegral_indicator_inv_le hm (max_le (hdR p hp) hDR.le)).trans ?_
      exact Real.log_le_log (div_pos (hD.trans hDR) hm)
        (div_le_div_of_nonneg_left hR (hdpos p) (le_max_left _ _))
    refine le_trans ?_ hsum
    rw [← integral_finsetSum _ fun p _ => hgint p]
    have hlin : IntegrableOn (fun t : ℝ => π / A * (t - 2 * D)) (Ioc D R) :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
    have hpt : ∀ t ∈ Ioc D R, π / A * (t - 2 * D) ≤
        ∑ p ∈ latticeBall x α τ c R, g p t := by
      intro t ht
      have ht0 : 0 < t := hD.trans ht.1
      have hsub : latticeBall x α τ c t ⊆ latticeBall x α τ c R := fun p hp =>
        (mem_latticeBall x hα hτ c R p).mpr
          (((mem_latticeBall x hα hτ c t p).mp hp).trans ht.2)
      have h1 : ∑ p ∈ latticeBall x α τ c t, g p t = (latticeBall x α τ c t).card * t⁻¹ := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun p hp => ?_
        have : t ∈ Ici (max (d p) D) :=
          max_le ((mem_latticeBall x hα hτ c t p).mp hp) ht.1.le
        simp only [hg, Set.indicator_of_mem this]
      have h2 : ∑ p ∈ latticeBall x α τ c t, g p t ≤ ∑ p ∈ latticeBall x α τ c R, g p t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
          Set.indicator_nonneg (fun s (hs : max (d p) D ≤ s) =>
            inv_nonneg.mpr ((hD.le.trans (le_max_right _ _)).trans hs)) t
      refine le_trans ?_ (h1 ▸ h2)
      have h3 : π * (t - D) ^ 2 / A ≤ (latticeBall x α τ c t).card :=
        card_latticeBall_ge x hα hτ c ht.1.le
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr ht0.le))
      have e : π * (t - D) ^ 2 / A * t⁻¹ - π / A * (t - 2 * D) = π * D ^ 2 / (A * t) := by
        field_simp
        ring
      have : 0 ≤ π * D ^ 2 / (A * t) := by positivity
      linarith
    refine le_trans ?_ (setIntegral_mono_on hlin
      (integrable_finsetSum _ fun p _ => hgint p) measurableSet_Ioc hpt)
    have hI : ∫ t in Ioc D R, π / A * (t - 2 * D) =
        π / A * ((R ^ 2 - D ^ 2) / 2 - 2 * D * (R - D)) := by
      rw [← intervalIntegral.integral_of_le hDR.le, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
          intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hI]
    have e : π / A * ((R ^ 2 - D ^ 2) / 2 - 2 * D * (R - D)) -
        (π * R ^ 2 / (2 * A) - 2 * π * D / A * R) = π / A * (3 * D ^ 2 / 2) := by
      field_simp
      ring
    have : 0 ≤ π / A * (3 * D ^ 2 / 2) := by positivity
    linarith

/-- The lattice log-sum with an error `K (1 + R)`, `K` depending only on `α` and `τ`. -/
theorem exists_lattice_log_sum {α : ℝ} (hα : 0 < α) {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ K : ℝ, ∀ x c : ℂ, (∀ p, latticePt x α τ p ≠ c) → ∀ R : ℝ, 0 ≤ R →
      π * R ^ 2 / (2 * (α * τ.im)) - K * (1 + R) ≤
        ∑ p ∈ latticeBall x α τ c R, Real.log (R / ‖latticePt x α τ p - c‖) := by
  refine ⟨2 * π * (α + ‖τ‖) / (α * τ.im), fun x c hc R hR => le_trans ?_
    (sum_log_latticeBall_ge x hα hτ c hc hR)⟩
  have hK : 0 ≤ 2 * π * (α + ‖τ‖) / (α * τ.im) := by
    have := mul_pos hα hτ
    positivity
  linarith [mul_le_mul_of_nonneg_left (show R ≤ 1 + R by linarith) hK]

end Frames
