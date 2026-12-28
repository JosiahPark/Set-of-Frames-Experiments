import FramesAudit.TheoremC
import FramesAudit.ParityCounts

/-!
# F4a. Failure at the excluded areas of Theorem E (rectangular lattices)

Roadmap item F4a. The obstruction half of Theorem E (§6 of the paper): for `r` windows with the
parities of `𝒰_r = span{h₀, …, h_{r−2}, h_r}` and a common Gaussian `e^{−ct²}` (`ℜc > 0`), the
multiwindow system over `αℤ × βℤ` is not a frame at area `δ = r − 1/q` (`p = rq − 1 > 0`) or at
`δ = r`. As in §5, a `σ`-twisted `p`-periodic input sequence `a` in the `η`-eigenspace of a
reflection is sent by the window `P_s` (parity `ε_s`) to samples `j ↦ Y_s(x + αj)` that are
`σ`-twisted, `q`-periodic and lie in the `ηε_s`-eigenspace of the reflection (`x = 0`) or of the
half-period reflection (`x = α/2`). When the input dimension exceeds the sum over the windows of the
output dimensions, one nonzero `a` annihilates every window: a common bounded kernel, so no frame
by Lemma 2.1. No Lemma 5.1 is needed. The counts are C1–C2 (the eigenspace dimensions) and C4 (the
excess of one for the paper's choices of `(x, σ, η)`).

Proved here:

* `exists_common_kernel`: `dim A > ∑ dim B_s` gives a common kernel vector of maps `A → B_s`.
* `isBoundedKernel_of_span`: a bounded kernel of a family is one of every family in its span (the
  kernel equations of Lemma 2.1 depend only on the span), and `not_frame_of_kernel`.
* `isBoundedKernel_of_winMap`, `exists_kernel_of_excess`, `exists_kernel_refl` (`x = 0`),
  `exists_kernel_halfRefl` (`x = α/2`): the multiwindow §5 Bloch step for any windows of parities `ε_s = ±1`.
* `sum_eigDim_eq_totalOutDim`: the sum over windows of `(q + ηε_s t)/2` is the paper's closed form
  `(rq + ηE t)/2` (`totalOutDim` in `ParityCounts.lean`).
* `theoremE_kernel_penultimate`, `theoremE_kernel_critical`: a nonzero common bounded kernel at
  `δ = r − 1/q` and at `δ = r`, for windows `P_s` with `P_s(−t) = (−1)^{d_s} P_s(t)` where
  `d = 0, …, r−2, r`. This needs no named hypothesis.
* `theoremE_fails_penultimate`, `theoremE_fails_critical`: from `BoundedKernelCriterion`, no family
  of polynomials in the span of such `P_s`, not all zero, gives a frame there.
* `hermiteC_comp_neg_X`, `hermiteDil_parity`, `hermiteDil_ne_zero`: `He_n(κt)` has parity
  `(−1)ⁿ` and is nonzero for `κ ≠ 0`. With `κ = 2√π` and `c = π` the windows `He_n(κt)e^{−πt²}`
  are nonzero multiples of the paper's normalized Hermite functions `h_n`.
* `theoremE_fails_hermite_penultimate`, `theoremE_fails_hermite_critical`: hence for any basis
  (any spanning family, not all zero) of `span{He_{d_s}(κt)}` and any `ℜc > 0`.

Conditional on `BoundedKernelCriterion` (Lemma 2.1, not proved; roadmap A3) where it says so.

What this file does NOT prove: the sufficiency half of Theorem E (roadmap F1, which needs Lemma 3.2),
the exclusion of `δ > r` (`DensityNecessity`), the transfer to non-rectangular lattices
(`MetaplecticCovariance`, roadmap F4), or that the paper's `h_n` are the functions named above
(the dilation identity of Hermite polynomials).
-/

namespace Frames

open Polynomial Module

/-! ### Linear algebra and the span of a kernel -/

theorem exists_common_kernel {A : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    {r : ℕ} {B : Fin r → Type*} [∀ s, AddCommGroup (B s)] [∀ s, Module ℂ (B s)]
    [∀ s, FiniteDimensional ℂ (B s)] (F : ∀ s, A →ₗ[ℂ] B s)
    (hdim : ∑ s, finrank ℂ (B s) < finrank ℂ A) :
    ∃ a : A, a ≠ 0 ∧ ∀ s, F s a = 0 := by
  have hlt : finrank ℂ (∀ s, B s) < finrank ℂ A := by
    rw [Module.finrank_pi_fintype]
    exact hdim
  obtain ⟨a, ha, ha0⟩ :=
    (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := LinearMap.pi F) hlt)
  refine ⟨a, ha0, fun s => ?_⟩
  have h1 := congrFun (LinearMap.mem_ker.mp ha) s
  exact h1

theorem isBoundedKernel_of_span {ι κ : Type} {c : ℂ} (hc : 0 < c.re) {Ps : ι → ℂ[X]}
    {α β x : ℝ} (hβ : β ≠ 0) {a : ℤ → ℂ} (ha : IsBoundedKernel c Ps α β x a) {Qs : κ → ℂ[X]}
    (hQ : ∀ i, Qs i ∈ Submodule.span ℂ (Set.range Ps)) : IsBoundedKernel c Qs α β x a := by
  obtain ⟨⟨M, hM⟩, h0⟩ := ha
  have key : ∀ Q ∈ Submodule.span ℂ (Set.range Ps),
      ∀ j : ℤ, ∑' k : ℤ, a k * polyGauss c Q (x + α * j - k / β) = 0 := by
    intro Q hQ'
    induction hQ' using Submodule.span_induction with
    | mem Q hmem =>
      obtain ⟨s, rfl⟩ := hmem
      exact h0 s
    | zero =>
      intro j
      simp [polyGauss]
    | add Q R _ _ hQR hRR =>
      intro j
      have e : ∑' k : ℤ, a k * polyGauss c (Q + R) (x + α * j - k / β) =
          ∑' k : ℤ, a k * polyGauss c Q (x + α * j - k / β) +
            ∑' k : ℤ, a k * polyGauss c R (x + α * j - k / β) := by
        simp only [polyGauss_add, mul_add]
        exact Summable.tsum_add (summable_polyGauss_shift hc Q hβ _ hM)
          (summable_polyGauss_shift hc R hβ _ hM)
      rw [e, hQR j, hRR j, add_zero]
    | smul s Q _ hQs =>
      intro j
      have e : ∑' k : ℤ, a k * polyGauss c (s • Q) (x + α * j - k / β) =
          s * ∑' k : ℤ, a k * polyGauss c Q (x + α * j - k / β) := by
        rw [← tsum_mul_left]
        congr 1
        funext k
        rw [polyGauss_smul]
        ring
      rw [e, hQs j, mul_zero]
  exact ⟨⟨M, hM⟩, fun i j => key (Qs i) (hQ i) j⟩

theorem not_frame_of_kernel (hBK : BoundedKernelCriterion) {ι : Type} [Fintype ι] {c : ℂ}
    (hc : 0 < c.re) {Qs : ι → ℂ[X]} (hQ : ∃ i, Qs i ≠ 0) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x : ℝ} {a : ℤ → ℂ} (ha : a ≠ 0) (hk : IsBoundedKernel c Qs α β x a) :
    ¬ IsFrame (fun i => polyGauss c (Qs i)) (Lattice.rect α β hα.ne' hβ.ne') :=
  fun hfr => ha ((hBK ι c hc Qs hQ α β hα hβ).mp hfr x a hk)

/-! ### The multiwindow Bloch step -/

/-- The samples of the window `Ps s`, restricted to `Ein → Eout s`. -/
noncomputable def winMap {r : ℕ} {c : ℂ} (hc : 0 < c.re) (Ps : Fin r → ℂ[X]) {α β : ℝ}
    (hβ : β ≠ 0) (x : ℝ) {p q : ℕ} (hp : 0 < p) {σ : ℂ} (hσ : σ * σ = 1) (hαq : α * q = p / β)
    (Ein : Submodule ℂ (twisted p σ)) (Eout : Fin r → Submodule ℂ (twisted q σ))
    (hmem : ∀ s, ∀ a ∈ Ein, twMap c hc (Ps s) x hβ hp hσ hαq a ∈ Eout s) (s : Fin r) :
    Ein →ₗ[ℂ] Eout s :=
  LinearMap.codRestrict (Eout s) ((twMap c hc (Ps s) x hβ hp hσ hαq).comp Ein.subtype)
    fun b => hmem s b b.2

theorem winMap_val {r : ℕ} {c : ℂ} (hc : 0 < c.re) (Ps : Fin r → ℂ[X]) {α β : ℝ}
    (hβ : β ≠ 0) (x : ℝ) {p q : ℕ} (hp : 0 < p) {σ : ℂ} (hσ : σ * σ = 1) (hαq : α * q = p / β)
    (Ein : Submodule ℂ (twisted p σ)) (Eout : Fin r → Submodule ℂ (twisted q σ)) (hmem)
    (s : Fin r) (b : Ein) :
    (((winMap hc Ps hβ x hp hσ hαq Ein Eout hmem s b : Eout s) : twisted q σ) : ℤ → ℂ) =
      sampleMap c hc (Ps s) α β x hβ hp hσ (b : twisted p σ) := rfl

/-- A common zero of the restricted sample maps is a bounded kernel of the windows. -/
theorem isBoundedKernel_of_winMap {r : ℕ} {c : ℂ} (hc : 0 < c.re) (Ps : Fin r → ℂ[X])
    {α β : ℝ} (hβ : β ≠ 0) (x : ℝ) {p q : ℕ} (hp : 0 < p) {σ : ℂ}
    (hσ : σ * σ = 1) (hαq : α * q = p / β)
    (Ein : Submodule ℂ (twisted p σ)) (Eout : Fin r → Submodule ℂ (twisted q σ))
    (hmem : ∀ s, ∀ a ∈ Ein, twMap c hc (Ps s) x hβ hp hσ hαq a ∈ Eout s) (a : Ein)
    (hF : ∀ s, winMap hc Ps hβ x hp hσ hαq Ein Eout hmem s a = 0) :
    IsBoundedKernel c Ps α β x ((a : twisted p σ) : ℤ → ℂ) := by
  refine ⟨⟨_, twisted_bounded hp hσ (a : twisted p σ).2⟩, fun s j => ?_⟩
  have h2 : sampleMap c hc (Ps s) α β x hβ hp hσ (a : twisted p σ) j = 0 := by
    rw [← winMap_val hc Ps hβ x hp hσ hαq Ein Eout hmem s a, hF s]
    rfl
  exact h2

theorem exists_kernel_of_excess {r : ℕ} {c : ℂ} (hc : 0 < c.re) (Ps : Fin r → ℂ[X])
    {α β : ℝ} (hβ : 0 < β) (x : ℝ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {σ : ℂ}
    (hσ : σ * σ = 1) (hαq : α * q = p / β)
    (Ein : Submodule ℂ (twisted p σ)) (Eout : Fin r → Submodule ℂ (twisted q σ))
    (hmem : ∀ s, ∀ a ∈ Ein, twMap c hc (Ps s) x hβ.ne' hp hσ hαq a ∈ Eout s)
    (hdim : ∑ s, finrank ℂ (Eout s) < finrank ℂ Ein) :
    ∃ a : ℤ → ℂ, a ≠ 0 ∧ IsBoundedKernel c Ps α β x a := by
  haveI : FiniteDimensional ℂ (twisted p σ) := twisted_finiteDimensional hp (sigma_ne_zero hσ)
  haveI : FiniteDimensional ℂ (twisted q σ) := twisted_finiteDimensional hq (sigma_ne_zero hσ)
  obtain ⟨a, ha, hF⟩ := exists_common_kernel (A := Ein) (B := fun s => Eout s)
    (winMap hc Ps hβ.ne' x hp hσ hαq Ein Eout hmem) hdim
  refine ⟨((a : twisted p σ) : ℤ → ℂ), fun h0 => ha (Subtype.ext (Subtype.ext h0)),
    isBoundedKernel_of_winMap hc Ps hβ.ne' x hp hσ hαq Ein Eout hmem a hF⟩

theorem eig_cases {η ε : ℤ} (hη : η = 1 ∨ η = -1) (hε : ε = 1 ∨ ε = -1) :
    η * ε = 1 ∨ η * ε = -1 := by
  rcases hη with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num

theorem sum_finrank_lt {r : ℕ} {Ein : Type*} [AddCommGroup Ein] [Module ℂ Ein]
    {E : Fin r → Type*} [∀ s, AddCommGroup (E s)] [∀ s, Module ℂ (E s)] {din : ℤ}
    {dout : Fin r → ℤ} (hin : (finrank ℂ Ein : ℤ) = din)
    (hout : ∀ s, (finrank ℂ (E s) : ℤ) = dout s) (hex : ∑ s, dout s < din) :
    ∑ s, finrank ℂ (E s) < finrank ℂ Ein := by
  have h2 : ∑ s, (finrank ℂ (E s) : ℤ) = ∑ s, dout s := Finset.sum_congr rfl fun s _ => hout s
  have h1 : ((∑ s, finrank ℂ (E s) : ℕ) : ℤ) < (finrank ℂ Ein : ℤ) := by
    rw [Nat.cast_sum, h2, hin]
    exact hex
  exact_mod_cast h1

/-- Windows of parities `ε_s`, samples at `x = 0`: an excess of input dimension gives a kernel. -/
theorem exists_kernel_refl {r : ℕ} {c : ℂ} (hc : 0 < c.re) (Ps : Fin r → ℂ[X])
    (ε : Fin r → ℤ) (hε : ∀ s, ε s = 1 ∨ ε s = -1)
    (hpar : ∀ s, (Ps s).comp (-X) = ((ε s : ℤ) : ℂ) • Ps s)
    {α β : ℝ} (hβ : 0 < β) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (harea : α * β = (p : ℝ) / q)
    (σ η : ℤ) (hσ1 : σ = 1 ∨ σ = -1) (hη : η = 1 ∨ η = -1)
    (hex : ∑ s, eigDim q (η * ε s) (reflTrace q σ) < eigDim p η (reflTrace p σ)) :
    ∃ a : ℤ → ℂ, a ≠ 0 ∧ IsBoundedKernel c Ps α β 0 a := by
  have hσ : (σ : ℂ) * σ = 1 := by rcases hσ1 with rfl | rfl <;> norm_num
  have hαq := area_period hβ hq harea
  refine exists_kernel_of_excess hc Ps hβ 0 hp hq hσ hαq (reflEig p σ hσ η)
    (fun s => reflEig q σ hσ ((η * ε s : ℤ) : ℂ)) ?_ ?_
  · intro s a ha
    refine mem_reflEig.mpr fun j => ?_
    have hin : ∀ k', (a : ℤ → ℂ) (-k') = (η : ℂ) * (a : ℤ → ℂ) k' := mem_reflEig.mp ha
    rw [twMap_val, sampleMap_apply, sampleMap_apply,
      show (0 : ℝ) + α * ((-j : ℤ) : ℝ) = -(0 + α * (j : ℝ)) by push_cast; ring,
      gaussSeries_neg (hpar s) hin]
    push_cast
    ring
  · have hin : (finrank ℂ (reflEig p σ hσ η) : ℤ) = eigDim p η (reflTrace p σ) :=
      finrank_eigenspace_twistedRefl hp σ η hσ1 hη
    have hout : ∀ s, (finrank ℂ (reflEig q σ hσ ((η * ε s : ℤ) : ℂ)) : ℤ) =
        eigDim q (η * ε s) (reflTrace q σ) := fun s =>
      finrank_eigenspace_twistedRefl hq σ (η * ε s) hσ1 (eig_cases hη (hε s))
    exact sum_finrank_lt (Ein := reflEig p σ hσ η)
      (E := fun s => reflEig q σ hσ ((η * ε s : ℤ) : ℂ)) hin hout hex

/-- Windows of parities `ε_s`, samples at `x = α/2`: an excess of input dimension gives a
kernel. -/
theorem exists_kernel_halfRefl {r : ℕ} {c : ℂ} (hc : 0 < c.re) (Ps : Fin r → ℂ[X])
    (ε : Fin r → ℤ) (hε : ∀ s, ε s = 1 ∨ ε s = -1)
    (hpar : ∀ s, (Ps s).comp (-X) = ((ε s : ℤ) : ℂ) • Ps s)
    {α β : ℝ} (hβ : 0 < β) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (harea : α * β = (p : ℝ) / q)
    (σ η : ℤ) (hσ1 : σ = 1 ∨ σ = -1) (hη : η = 1 ∨ η = -1)
    (hex : ∑ s, eigDim q (η * ε s) (halfReflTrace q σ) < eigDim p η (reflTrace p σ)) :
    ∃ a : ℤ → ℂ, a ≠ 0 ∧ IsBoundedKernel c Ps α β (α / 2) a := by
  have hσ : (σ : ℂ) * σ = 1 := by rcases hσ1 with rfl | rfl <;> norm_num
  have hαq := area_period hβ hq harea
  refine exists_kernel_of_excess hc Ps hβ (α / 2) hp hq hσ hαq (reflEig p σ hσ η)
    (fun s => halfReflEig q σ hσ ((η * ε s : ℤ) : ℂ)) ?_ ?_
  · intro s a ha
    refine mem_halfReflEig.mpr fun j => ?_
    have hin : ∀ k', (a : ℤ → ℂ) (-k') = (η : ℂ) * (a : ℤ → ℂ) k' := mem_reflEig.mp ha
    rw [twMap_val, sampleMap_apply, sampleMap_apply,
      show α / 2 + α * ((-j - 1 : ℤ) : ℝ) = -(α / 2 + α * (j : ℝ)) by push_cast; ring,
      gaussSeries_neg (hpar s) hin]
    push_cast
    ring
  · have hin : (finrank ℂ (reflEig p σ hσ η) : ℤ) = eigDim p η (reflTrace p σ) :=
      finrank_eigenspace_twistedRefl hp σ η hσ1 hη
    have hout : ∀ s, (finrank ℂ (halfReflEig q σ hσ ((η * ε s : ℤ) : ℂ)) : ℤ) =
        eigDim q (η * ε s) (halfReflTrace q σ) := fun s =>
      finrank_eigenspace_twistedHalfRefl hq σ (η * ε s) hσ1 (eig_cases hη (hε s))
    exact sum_finrank_lt (Ein := reflEig p σ hσ η)
      (E := fun s => halfReflEig q σ hσ ((η * ε s : ℤ) : ℂ)) hin hout hex

/-! ### The counts of §6 -/

theorem reflTrace_parity (m : ℕ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ((m : ℤ) + reflTrace m σ) % 2 = 0 := by
  unfold reflTrace
  rcases hσ with rfl | rfl <;> split_ifs <;> omega

theorem halfReflTrace_parity (m : ℕ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ((m : ℤ) + halfReflTrace m σ) % 2 = 0 := by
  unfold halfReflTrace
  rcases hσ with rfl | rfl <;> split_ifs <;> omega

/-- `∑_s (q + ηε_s t)/2 = (rq + η(∑_s ε_s)t)/2` when every `q + ηε_s t` is even. -/
theorem sum_eigDim_eq_totalOutDim (r q : ℕ) {η t : ℤ} (ε : Fin r → ℤ)
    (hε : ∀ s, ε s = 1 ∨ ε s = -1) (hη : η = 1 ∨ η = -1) (ht : ((q : ℤ) + t) % 2 = 0) :
    ∑ s, eigDim q (η * ε s) t = totalOutDim r q η (∑ s, ε s) t := by
  have h2 : ∀ s, 2 * eigDim q (η * ε s) t = (q : ℤ) + η * ε s * t := by
    intro s
    unfold eigDim
    rcases eig_cases hη (hε s) with h | h <;> rw [h] <;> omega
  have e1 : ∑ s, 2 * eigDim q (η * ε s) t = ∑ s, ((q : ℤ) + η * ε s * t) :=
    Finset.sum_congr rfl fun s _ => h2 s
  have e2 : ∑ s : Fin r, ((q : ℤ) + η * ε s * t) = (r : ℤ) * q + η * (∑ s, ε s) * t := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  have e3 : 2 * ∑ s, eigDim q (η * ε s) t = ∑ s, 2 * eigDim q (η * ε s) t := Finset.mul_sum _ _ _
  unfold totalOutDim
  rw [Nat.cast_mul]
  omega

/-- The integer parity `(−1)^{d_s}` of the `s`-th window of `𝒰_r` (`d = 0, …, r−2, r`). -/
def missingParity (r : ℕ) (s : Fin r) : ℤ := (-1) ^ missingProfile r s

theorem missingParity_cases (r : ℕ) (s : Fin r) : missingParity r s = 1 ∨ missingParity r s = -1 :=
  neg_one_pow_eq_or (R := ℤ) _

theorem missingParity_parity {r : ℕ} {Ps : Fin r → ℂ[X]}
    (hpar : ∀ s, (Ps s).comp (-X) = (-1 : ℂ) ^ missingProfile r s • Ps s) (s : Fin r) :
    (Ps s).comp (-X) = ((missingParity r s : ℤ) : ℂ) • Ps s := by
  have e : ((missingParity r s : ℤ) : ℂ) = (-1 : ℂ) ^ missingProfile r s := by
    simp [missingParity]
  rw [e]
  exact hpar s

/-! ### Theorem E: the excluded areas -/

/-- At `δ = r − 1/q` (`p = rq − 1 > 0`), windows with the parities of `𝒰_r` have a nonzero common
bounded kernel (no named hypothesis). -/
theorem theoremE_kernel_penultimate {k : ℕ} {c : ℂ} (hc : 0 < c.re) (Ps : Fin (k + 1) → ℂ[X])
    (hpar : ∀ s, (Ps s).comp (-X) = (-1 : ℂ) ^ missingProfile (k + 1) s • Ps s)
    {α β : ℝ} (hβ : 0 < β) {p q : ℕ} (hp0 : 0 < p) (hp : p + 1 = (k + 1) * q)
    (harea : α * β = (p : ℝ) / q) :
    ∃ x : ℝ, ∃ a : ℤ → ℂ, a ≠ 0 ∧ IsBoundedKernel c Ps α β x a := by
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hp
      omega
    · exact h
  have hε := missingParity_cases (k + 1)
  have hpar' := missingParity_parity hpar
  have hE : ∑ s, missingParity (k + 1) s = missingParitySum (k + 1) := rfl
  rcases Nat.mod_two_eq_zero_or_one (k + 1) with hr | hr
  · rcases Nat.mod_two_eq_zero_or_one q with hqe | hqo
    · -- `r`, `q` even: `x = 0`, `σ = 1`, `η = −1`
      have hex := theoremE_excess_even_even k q p hr hqe hp
      refine ⟨0, exists_kernel_refl hc Ps _ hε hpar' hβ hp0 hq harea 1 (-1) (Or.inl rfl)
        (Or.inr rfl) ?_⟩
      rw [sum_eigDim_eq_totalOutDim (k + 1) q _ hε (Or.inr rfl)
        (reflTrace_parity q (Or.inl rfl)), hE]
      omega
    · -- `r` even, `q` odd: `x = α/2`, `σ = −1`, `η = 1`
      have hex := theoremE_excess_even_odd k q p hr hqo hp
      refine ⟨α / 2, exists_kernel_halfRefl hc Ps _ hε hpar' hβ hp0 hq harea (-1) 1
        (Or.inr rfl) (Or.inl rfl) ?_⟩
      rw [sum_eigDim_eq_totalOutDim (k + 1) q _ hε (Or.inl rfl)
        (halfReflTrace_parity q (Or.inr rfl)), hE]
      omega
  · -- `r` odd: `x = 0`, `σ = η = 1`
    have hex := theoremE_excess_odd k q p hr hp
    refine ⟨0, exists_kernel_refl hc Ps _ hε hpar' hβ hp0 hq harea 1 1 (Or.inl rfl)
      (Or.inl rfl) ?_⟩
    rw [sum_eigDim_eq_totalOutDim (k + 1) q _ hε (Or.inl rfl)
      (reflTrace_parity q (Or.inl rfl)), hE]
    omega

/-- At the critical area `δ = r`, windows with the parities of `𝒰_r` have a nonzero common
bounded kernel (no named hypothesis). -/
theorem theoremE_kernel_critical {k : ℕ} {c : ℂ} (hc : 0 < c.re) (Ps : Fin (k + 1) → ℂ[X])
    (hpar : ∀ s, (Ps s).comp (-X) = (-1 : ℂ) ^ missingProfile (k + 1) s • Ps s)
    {α β : ℝ} (hβ : 0 < β) (harea : α * β = ((k + 1 : ℕ) : ℝ)) :
    ∃ a : ℤ → ℂ, a ≠ 0 ∧ IsBoundedKernel c Ps α β 0 a := by
  have harea' : α * β = ((k + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by
    rw [Nat.cast_one, div_one]
    exact harea
  have hε := missingParity_cases (k + 1)
  have hpar' := missingParity_parity hpar
  have hE : ∑ s, missingParity (k + 1) s = missingParitySum (k + 1) := rfl
  rcases Nat.mod_two_eq_zero_or_one (k + 1) with hr | hr
  · -- `r` even: `σ = η = −1`
    have hex := theoremE_excess_critical_even k hr
    refine exists_kernel_refl (p := k + 1) (q := 1) hc Ps _ hε hpar' hβ (by omega) Nat.one_pos
      harea' (-1) (-1) (Or.inr rfl) (Or.inr rfl) ?_
    rw [sum_eigDim_eq_totalOutDim (k + 1) 1 _ hε (Or.inr rfl)
      (reflTrace_parity 1 (Or.inr rfl)), hE]
    omega
  · -- `r` odd: `σ = η = 1`
    have hex := theoremE_excess_critical_odd k hr
    refine exists_kernel_refl (p := k + 1) (q := 1) hc Ps _ hε hpar' hβ (by omega) Nat.one_pos
      harea' 1 1 (Or.inl rfl) (Or.inl rfl) ?_
    rw [sum_eigDim_eq_totalOutDim (k + 1) 1 _ hε (Or.inl rfl)
      (reflTrace_parity 1 (Or.inl rfl)), hE]
    omega

/-- **Theorem E, failure at `δ = r − 1/q`** on `αℤ × βℤ` (conditional on Lemma 2.1): no family of
polynomials in the span of windows with the parities of `𝒰_r`, not all zero, gives a frame. -/
theorem theoremE_fails_penultimate (hBK : BoundedKernelCriterion) {k : ℕ} {c : ℂ}
    (hc : 0 < c.re) (Ps : Fin (k + 1) → ℂ[X])
    (hpar : ∀ s, (Ps s).comp (-X) = (-1 : ℂ) ^ missingProfile (k + 1) s • Ps s)
    {ι : Type} [Fintype ι] (Qs : ι → ℂ[X]) (hspan : ∀ i, Qs i ∈ Submodule.span ℂ (Set.range Ps))
    (hQ : ∃ i, Qs i ≠ 0) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {p q : ℕ} (hp0 : 0 < p)
    (hp : p + 1 = (k + 1) * q) (harea : α * β = (p : ℝ) / q) :
    ¬ IsFrame (fun i => polyGauss c (Qs i)) (Lattice.rect α β hα.ne' hβ.ne') := by
  obtain ⟨x, a, ha, hk⟩ := theoremE_kernel_penultimate hc Ps hpar hβ hp0 hp harea
  exact not_frame_of_kernel hBK hc hQ hα hβ ha (isBoundedKernel_of_span hc hβ.ne' hk hspan)

/-- **Theorem E, failure at `δ = r`** on `αℤ × βℤ` (conditional on Lemma 2.1). -/
theorem theoremE_fails_critical (hBK : BoundedKernelCriterion) {k : ℕ} {c : ℂ}
    (hc : 0 < c.re) (Ps : Fin (k + 1) → ℂ[X])
    (hpar : ∀ s, (Ps s).comp (-X) = (-1 : ℂ) ^ missingProfile (k + 1) s • Ps s)
    {ι : Type} [Fintype ι] (Qs : ι → ℂ[X]) (hspan : ∀ i, Qs i ∈ Submodule.span ℂ (Set.range Ps))
    (hQ : ∃ i, Qs i ≠ 0) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (harea : α * β = ((k + 1 : ℕ) : ℝ)) :
    ¬ IsFrame (fun i => polyGauss c (Qs i)) (Lattice.rect α β hα.ne' hβ.ne') := by
  obtain ⟨a, ha, hk⟩ := theoremE_kernel_critical hc Ps hpar hβ harea
  exact not_frame_of_kernel hBK hc hQ hα hβ ha (isBoundedKernel_of_span hc hβ.ne' hk hspan)

/-! ### The Hermite windows -/

theorem hermiteC_succ (n : ℕ) :
    hermiteC (n + 1) = X * hermiteC n - derivative (hermiteC n) := by
  simp only [hermiteC, hermite_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.derivative_map]

/-- `He_n(−t) = (−1)ⁿ He_n(t)`. -/
theorem hermiteC_comp_neg_X (n : ℕ) :
    (hermiteC n).comp (-X) = (-1 : ℂ) ^ n • hermiteC n := by
  rw [smul_eq_C_mul]
  induction n with
  | zero => simp [hermiteC, hermite_zero]
  | succ n ih =>
    have hd : (derivative (hermiteC n)).comp (-X) =
        -(C ((-1 : ℂ) ^ n) * derivative (hermiteC n)) := by
      have h1 := derivative_comp (hermiteC n) (-X)
      rw [ih, derivative_C_mul, derivative_neg, derivative_X] at h1
      rw [h1]
      ring
    rw [hermiteC_succ, sub_comp, mul_comp, X_comp, ih, hd, pow_succ, C_mul, C_neg, C_1]
    ring

/-- The dilated Hermite polynomial `He_n(κt)` has parity `(−1)ⁿ`. -/
theorem hermiteDil_parity (n : ℕ) (κ : ℂ) :
    ((hermiteC n).comp (C κ * X)).comp (-X) = (-1 : ℂ) ^ n • (hermiteC n).comp (C κ * X) := by
  have h1 : (C κ * X).comp (-X) = (-X).comp (C κ * X) := by
    rw [mul_comp, C_comp, X_comp, neg_comp, X_comp, mul_neg]
  rw [comp_assoc, h1, ← comp_assoc, hermiteC_comp_neg_X, smul_comp]

theorem hermiteDil_ne_zero (n : ℕ) {κ : ℂ} (hκ : κ ≠ 0) : (hermiteC n).comp (C κ * X) ≠ 0 := by
  have hq : (C κ * X).natDegree ≠ 0 := by
    rw [natDegree_C_mul_X κ hκ]
    exact one_ne_zero
  have hm : (hermiteC n).Monic := (hermite_monic n).map (Int.castRingHom ℂ)
  rw [← leadingCoeff_ne_zero, leadingCoeff_comp hq, hm.leadingCoeff, one_mul,
    leadingCoeff_C_mul_X]
  exact pow_ne_zero _ hκ

/-- **Theorem E, failure at `δ = r − 1/q`** for the Hermite family: any family spanning a subspace
of `span{He_{d_s}(κt)}` (`d = 0, …, r−2, r`), not all zero, with any `ℜc > 0`, is not a frame over
`αℤ × βℤ` (conditional on Lemma 2.1). -/
theorem theoremE_fails_hermite_penultimate (hBK : BoundedKernelCriterion) {k : ℕ} {c : ℂ}
    (hc : 0 < c.re) (κ : ℂ) {ι : Type} [Fintype ι] (Qs : ι → ℂ[X])
    (hspan : ∀ i, Qs i ∈ Submodule.span ℂ
      (Set.range fun s : Fin (k + 1) => (hermiteC (missingProfile (k + 1) s)).comp (C κ * X)))
    (hQ : ∃ i, Qs i ≠ 0) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {p q : ℕ} (hp0 : 0 < p)
    (hp : p + 1 = (k + 1) * q) (harea : α * β = (p : ℝ) / q) :
    ¬ IsFrame (fun i => polyGauss c (Qs i)) (Lattice.rect α β hα.ne' hβ.ne') :=
  theoremE_fails_penultimate hBK hc
    (fun s : Fin (k + 1) => (hermiteC (missingProfile (k + 1) s)).comp (C κ * X))
    (fun s => hermiteDil_parity (missingProfile (k + 1) s) κ) Qs hspan hQ hα hβ hp0 hp harea

/-- **Theorem E, failure at `δ = r`** for the Hermite family (conditional on Lemma 2.1). -/
theorem theoremE_fails_hermite_critical (hBK : BoundedKernelCriterion) {k : ℕ} {c : ℂ}
    (hc : 0 < c.re) (κ : ℂ) {ι : Type} [Fintype ι] (Qs : ι → ℂ[X])
    (hspan : ∀ i, Qs i ∈ Submodule.span ℂ
      (Set.range fun s : Fin (k + 1) => (hermiteC (missingProfile (k + 1) s)).comp (C κ * X)))
    (hQ : ∃ i, Qs i ≠ 0) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (harea : α * β = ((k + 1 : ℕ) : ℝ)) :
    ¬ IsFrame (fun i => polyGauss c (Qs i)) (Lattice.rect α β hα.ne' hβ.ne') :=
  theoremE_fails_critical hBK hc
    (fun s : Fin (k + 1) => (hermiteC (missingProfile (k + 1) s)).comp (C κ * X))
    (fun s => hermiteDil_parity (missingProfile (k + 1) s) κ) Qs hspan hQ hα hβ harea

/-- The Hermite windows themselves (`κ ≠ 0`) at `δ = r − 1/q` and `δ = r`. -/
theorem theoremE_fails_hermite_self (hBK : BoundedKernelCriterion) {k : ℕ} {c : ℂ}
    (hc : 0 < c.re) {κ : ℂ} (hκ : κ ≠ 0) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (harea : (∃ p q : ℕ, 0 < p ∧ p + 1 = (k + 1) * q ∧ α * β = (p : ℝ) / q) ∨
      α * β = ((k + 1 : ℕ) : ℝ)) :
    ¬ IsFrame (fun s : Fin (k + 1) => polyGauss c ((hermiteC (missingProfile (k + 1) s)).comp
      (C κ * X))) (Lattice.rect α β hα.ne' hβ.ne') := by
  have hspan : ∀ s : Fin (k + 1), (hermiteC (missingProfile (k + 1) s)).comp (C κ * X) ∈
      Submodule.span ℂ (Set.range fun s : Fin (k + 1) =>
        (hermiteC (missingProfile (k + 1) s)).comp (C κ * X)) :=
    fun s => Submodule.subset_span ⟨s, rfl⟩
  have hQ : ∃ s : Fin (k + 1), (hermiteC (missingProfile (k + 1) s)).comp (C κ * X) ≠ 0 :=
    ⟨0, hermiteDil_ne_zero _ hκ⟩
  rcases harea with ⟨p, q, hp0, hp, harea⟩ | harea
  · exact theoremE_fails_hermite_penultimate hBK hc κ
      (fun s : Fin (k + 1) => (hermiteC (missingProfile (k + 1) s)).comp (C κ * X)) hspan hQ hα hβ
      hp0 hp harea
  · exact theoremE_fails_hermite_critical hBK hc κ
      (fun s : Fin (k + 1) => (hermiteC (missingProfile (k + 1) s)).comp (C κ * X)) hspan hQ hα hβ
      harea

end Frames
