import FramesAudit.GaussSum
import FramesAudit.Inputs
import FramesAudit.ReflectionTrace

/-!
# F3. Theorem C, conditional on Lemma 5.1

Roadmap item F3. Theorem C of the paper (parity-refined endpoint sharpness): if `δ = p/q < 1` is
reduced and `n = q − p`, then for every `ℜc > 0` and every lattice `Λ` of area `δ` there is a
polynomial `P` of degree `n` with `P(−t) = (−1)ⁿ P(t)` such that `𝒢(P e^{−ct²}, Λ)` is not a frame.

The proof is the one of §5. On `αℤ × βℤ` with `αβ = p/q`, a `σ`-twisted `p`-periodic input sequence
`a` in the `η`-eigenspace of the reflection gives a series `Y(y) = ∑ₖ aₖ g(y − k/β)` with
`Y(y + p/β) = σY(y)` and `Y(−y) = εηY(y)`. Its samples `j ↦ Y(x + αj)` are `σ`-twisted and
`q`-periodic, and lie in an eigenspace of the reflection (`x = 0`) or of the half-period reflection
(`x = α/2`). The dimension counts C1–C3 make this a linear family, parametrized by the `k + 1`
polynomials of parity `n` and degree `≤ n`, of maps from an `m`-dimensional space to an
`(m + k − 1)`-dimensional one. Lemma 5.1 (or, for `k = 0`, a dimension count) gives a nonzero
polynomial and a nonzero input sequence with all samples zero: a bounded kernel, so not a frame.

What is proved here, with every unproved statement an explicit hypothesis:

* `pencil_abstract`, `exists_pencil_kernel`: Lemma 5.1 in matrix form (`RectangularPencilObstruction`)
  implies its basis-free form; for `k = 0` the kernel exists without it.
* `gaussSeries_add_period`, `gaussSeries_neg`, `twisted_bounded`, `sampleMap`: the series, its
  twisted periodicity and parity, and the sampling map (linear by `GaussSum.lean`).
* `parityPoly`: the polynomials `∑ᵢ tᵢ X^{n−2i}`, nonzero for `t ≠ 0`, of degree `≤ n` and parity `n`.
* `theoremC_rect_even`, `theoremC_rect_odd`: the rectangular case for `n = 2k` and `n = 2k + 1`,
  from `BoundedKernelCriterion` and `Lemma51`.
* `degParity_comp_neg`, `degParity_symm_parity`: a degree- and parity-preserving `T` commutes with
  `P ↦ P(−X)`, so `T⁻¹` preserves parity.
* `theoremC`: every lattice, from `MetaplecticCovariance` as well: a nonzero `P` of degree `≤ n` and
  parity `n` with `𝒢(P e^{−ct²}, Λ)` not a frame.
* `theoremC_exact`: the degree is exactly `n`, given in addition `RationalSufficiency`, the rational
  half of Theorem A's sufficiency (roadmap F2, not proved), as the paper does.

What this file does NOT prove: Lemma 5.1 in general (roadmap D3; it is the hypothesis `Lemma51`),
`BoundedKernelCriterion`, `MetaplecticCovariance` (Section A3) and `RationalSufficiency` (F2).
-/

namespace Frames

open Polynomial Module

/-! ### Lemma 5.1 as a named hypothesis -/

/-- Lemma 5.1 for given `m, k`: every `(k+1)`-parameter linear family of `(m+k−1) × m` complex
matrices has a member with a nonzero kernel vector at a nonzero parameter. -/
def RectangularPencilObstruction (m k : ℕ) : Prop :=
  ∀ M : Fin (k + 1) → Matrix (Fin (m + k - 1)) (Fin m) ℂ,
    ∃ t : Fin (k + 1) → ℂ, t ≠ 0 ∧ ∃ v : Fin m → ℂ, v ≠ 0 ∧ Matrix.mulVec (∑ i, t i • M i) v = 0

/-- Lemma 5.1 of the paper (`m ≥ 1`, `k ≥ 1`), as a named hypothesis (roadmap D3). -/
def Lemma51 : Prop := ∀ m k : ℕ, 1 ≤ m → 1 ≤ k → RectangularPencilObstruction m k

theorem pencil_abstract {m k : ℕ} (h : RectangularPencilObstruction m k)
    {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    (hA : finrank ℂ A = m) (hB : finrank ℂ B = m + k - 1)
    (F : (Fin (k + 1) → ℂ) →ₗ[ℂ] A →ₗ[ℂ] B) :
    ∃ t : Fin (k + 1) → ℂ, t ≠ 0 ∧ ∃ a : A, a ≠ 0 ∧ F t a = 0 := by
  let bA : Basis (Fin m) ℂ A := Module.finBasisOfFinrankEq ℂ A hA
  let bB : Basis (Fin (m + k - 1)) ℂ B := Module.finBasisOfFinrankEq ℂ B hB
  obtain ⟨t, ht, v, hv, hMv⟩ := h (fun i => LinearMap.toMatrix bA bB (F (Pi.single i 1)))
  have ht' : t = ∑ i, t i • (Pi.single i (1 : ℂ) : Fin (k + 1) → ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hFt : F t = ∑ i, t i • F (Pi.single i 1) := by
    conv_lhs => rw [ht']
    rw [map_sum]
    simp only [map_smul]
  have hsum : (∑ i, t i • LinearMap.toMatrix bA bB (F (Pi.single i 1))) =
      LinearMap.toMatrix bA bB (F t) := by
    rw [hFt, map_sum]
    simp only [map_smul]
  refine ⟨t, ht, bA.equivFun.symm v, ?_, ?_⟩
  · intro h0
    apply hv
    have h1 := congrArg bA.equivFun h0
    rwa [LinearEquiv.apply_symm_apply, map_zero] at h1
  · have key : Matrix.mulVec (LinearMap.toMatrix bA bB (F t)) v = 0 := by
      rw [← hsum]
      exact hMv
    have hv' : (bA.repr (bA.equivFun.symm v) : Fin m → ℂ) = v := by
      rw [← Basis.equivFun_apply]
      exact bA.equivFun.apply_symm_apply v
    have h2 := LinearMap.toMatrix_mulVec_repr bA bB (F t) (bA.equivFun.symm v)
    rw [hv', key] at h2
    have h3 : bB.equivFun (F t (bA.equivFun.symm v)) = 0 := by
      rw [Basis.equivFun_apply]
      exact h2.symm
    exact (LinearEquiv.map_eq_zero_iff bB.equivFun).mp h3

theorem exists_pencil_kernel (hL : Lemma51) {m k : ℕ} (hm : 1 ≤ m)
    {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    (hA : finrank ℂ A = m) (hB : finrank ℂ B = m + k - 1)
    (F : (Fin (k + 1) → ℂ) →ₗ[ℂ] A →ₗ[ℂ] B) :
    ∃ t : Fin (k + 1) → ℂ, t ≠ 0 ∧ ∃ a : A, a ≠ 0 ∧ F t a = 0 := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have hlt : finrank ℂ B < finrank ℂ A := by omega
    obtain ⟨a, ha, ha0⟩ :=
      (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := F (fun _ => 1)) hlt)
    refine ⟨fun _ => 1, ?_, a, ha0, LinearMap.mem_ker.mp ha⟩
    intro h
    have h1 := congrFun h 0
    simp at h1
  · exact pencil_abstract (hL m k hm hk) hA hB F

/-! ### The series `Y` and its symmetries -/

/-- `Y(y) = ∑ₖ aₖ g(y − k/β)` for the window `g = P e^{−ct²}`. -/
noncomputable def gaussSeries (c : ℂ) (P : ℂ[X]) (β : ℝ) (a : ℤ → ℂ) (y : ℝ) : ℂ :=
  ∑' k : ℤ, a k * polyGauss c P (y - k / β)

theorem gaussSeries_add_period {c : ℂ} {P : ℂ[X]} {β : ℝ} {a : ℤ → ℂ} {p : ℕ} {σ : ℂ}
    (ha : a ∈ twisted p σ) (y : ℝ) :
    gaussSeries c P β a (y + p / β) = σ * gaussSeries c P β a y := by
  unfold gaussSeries
  refine ((Equiv.addRight (p : ℤ)).tsum_eq _).symm.trans ?_
  rw [← tsum_mul_left]
  congr 1
  funext k
  simp only [Equiv.coe_addRight]
  rw [mem_twisted.mp ha k,
    show y + (p : ℝ) / β - ((k + (p : ℤ) : ℤ) : ℝ) / β = y - (k : ℝ) / β by push_cast; ring]
  ring

theorem gaussSeries_neg {c : ℂ} {P : ℂ[X]} {ε η : ℂ} (hP : P.comp (-X) = ε • P) {β : ℝ}
    {a : ℤ → ℂ} (ha : ∀ k, a (-k) = η * a k) (y : ℝ) :
    gaussSeries c P β a (-y) = ε * η * gaussSeries c P β a y := by
  unfold gaussSeries
  refine ((Equiv.neg ℤ).tsum_eq _).symm.trans ?_
  rw [← tsum_mul_left]
  congr 1
  funext k
  simp only [Equiv.neg_apply]
  rw [ha k, show -y - ((-k : ℤ) : ℝ) / β = -(y - (k : ℝ) / β) by push_cast; ring,
    polyGauss_neg_of_parity c hP]
  ring

theorem twisted_bounded {p : ℕ} (hp : 0 < p) {σ : ℂ} (hσ : σ * σ = 1) {a : ℤ → ℂ}
    (ha : a ∈ twisted p σ) : ∀ k, ‖a k‖ ≤ ∑ i : Fin p, ‖a ((i : ℕ) : ℤ)‖ := by
  intro k
  have hn : ‖σ‖ = 1 := by
    have h1 : ‖σ‖ * ‖σ‖ = 1 := by rw [← norm_mul, hσ, norm_one]
    rcases mul_self_eq_one_iff.mp h1 with h | h
    · exact h
    · linarith [norm_nonneg σ]
  rw [twisted_decomp hp (sigma_ne_zero hσ) ha k, norm_mul, norm_zpow, hn, one_zpow, one_mul]
  exact Finset.single_le_sum (f := fun i : Fin p => ‖a ((i : ℕ) : ℤ)‖)
    (fun i _ => norm_nonneg _) (Finset.mem_univ _)

/-! ### The sampling map -/

/-- The samples `j ↦ Y(x + αj)` of a twisted input sequence, as a linear map. -/
noncomputable def sampleMap (c : ℂ) (hc : 0 < c.re) (P : ℂ[X]) (α β x : ℝ) (hβ : β ≠ 0)
    {p : ℕ} (hp : 0 < p) {σ : ℂ} (hσ : σ * σ = 1) : twisted p σ →ₗ[ℂ] (ℤ → ℂ) where
  toFun a := fun j => gaussSeries c P β (a : ℤ → ℂ) (x + α * j)
  map_add' a b := by
    funext j
    simp only [gaussSeries, Submodule.coe_add, Pi.add_apply, add_mul]
    exact Summable.tsum_add (summable_polyGauss_shift hc P hβ _ (twisted_bounded hp hσ a.2))
      (summable_polyGauss_shift hc P hβ _ (twisted_bounded hp hσ b.2))
  map_smul' s a := by
    funext j
    simp only [gaussSeries, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_assoc]
    exact tsum_mul_left

theorem sampleMap_apply (c : ℂ) (hc : 0 < c.re) (P : ℂ[X]) (α β x : ℝ) (hβ : β ≠ 0)
    {p : ℕ} (hp : 0 < p) {σ : ℂ} (hσ : σ * σ = 1) (a : twisted p σ) (j : ℤ) :
    sampleMap c hc P α β x hβ hp hσ a j = gaussSeries c P β (a : ℤ → ℂ) (x + α * j) := rfl

theorem sampleMap_add_poly (c : ℂ) (hc : 0 < c.re) (P Q : ℂ[X]) (α β x : ℝ) (hβ : β ≠ 0)
    {p : ℕ} (hp : 0 < p) {σ : ℂ} (hσ : σ * σ = 1) (a : twisted p σ) :
    sampleMap c hc (P + Q) α β x hβ hp hσ a =
      sampleMap c hc P α β x hβ hp hσ a + sampleMap c hc Q α β x hβ hp hσ a := by
  funext j
  simp only [sampleMap_apply, Pi.add_apply, gaussSeries, polyGauss_add, mul_add]
  exact Summable.tsum_add (summable_polyGauss_shift hc P hβ _ (twisted_bounded hp hσ a.2))
    (summable_polyGauss_shift hc Q hβ _ (twisted_bounded hp hσ a.2))

theorem sampleMap_smul_poly (c : ℂ) (hc : 0 < c.re) (s : ℂ) (P : ℂ[X]) (α β x : ℝ)
    (hβ : β ≠ 0) {p : ℕ} (hp : 0 < p) {σ : ℂ} (hσ : σ * σ = 1) (a : twisted p σ) :
    sampleMap c hc (s • P) α β x hβ hp hσ a = s • sampleMap c hc P α β x hβ hp hσ a := by
  funext j
  simp only [sampleMap_apply, Pi.smul_apply, smul_eq_mul, gaussSeries, polyGauss_smul]
  rw [← tsum_mul_left]
  congr 1
  funext k
  ring

theorem sampleMap_mem_twisted (c : ℂ) (hc : 0 < c.re) (P : ℂ[X]) {α β : ℝ} (x : ℝ)
    (hβ : β ≠ 0) {p q : ℕ} (hp : 0 < p) {σ : ℂ} (hσ : σ * σ = 1) (hαq : α * q = p / β)
    (a : twisted p σ) : sampleMap c hc P α β x hβ hp hσ a ∈ twisted q σ := by
  rw [mem_twisted]
  intro j
  rw [sampleMap_apply, sampleMap_apply, ← gaussSeries_add_period a.2]
  congr 1
  push_cast
  linear_combination hαq

/-- The samples as a map into `σ`-twisted `q`-periodic sequences. -/
noncomputable def twMap (c : ℂ) (hc : 0 < c.re) (P : ℂ[X]) {α β : ℝ} (x : ℝ) (hβ : β ≠ 0)
    {p q : ℕ} (hp : 0 < p) {σ : ℂ} (hσ : σ * σ = 1) (hαq : α * q = p / β) :
    twisted p σ →ₗ[ℂ] twisted q σ :=
  LinearMap.codRestrict (twisted q σ) (sampleMap c hc P α β x hβ hp hσ)
    (sampleMap_mem_twisted c hc P x hβ hp hσ hαq)

theorem twMap_val (c : ℂ) (hc : 0 < c.re) (P : ℂ[X]) {α β : ℝ} (x : ℝ) (hβ : β ≠ 0)
    {p q : ℕ} (hp : 0 < p) {σ : ℂ} (hσ : σ * σ = 1) (hαq : α * q = p / β) (a : twisted p σ) :
    ((twMap c hc P x hβ hp hσ hαq a : twisted q σ) : ℤ → ℂ) =
      sampleMap c hc P α β x hβ hp hσ a := rfl

/-! ### Eigenspaces of the two reflections -/

/-- The `η`-eigenspace of `c ↦ c(−·)` on `σ`-twisted `m`-periodic sequences. -/
noncomputable abbrev reflEig (m : ℕ) (σ : ℂ) (hσ : σ * σ = 1) (η : ℂ) : Submodule ℂ (twisted m σ) :=
  LinearMap.ker (twistedRefl m σ hσ - η • LinearMap.id)

/-- The `η`-eigenspace of `c ↦ c(−· − 1)` on `σ`-twisted `m`-periodic sequences. -/
noncomputable abbrev halfReflEig (m : ℕ) (σ : ℂ) (hσ : σ * σ = 1) (η : ℂ) : Submodule ℂ (twisted m σ) :=
  LinearMap.ker (twistedHalfRefl m σ hσ - η • LinearMap.id)

theorem mem_reflEig {m : ℕ} {σ : ℂ} {hσ : σ * σ = 1} {η : ℂ} {a : twisted m σ} :
    a ∈ reflEig m σ hσ η ↔ ∀ k, (a : ℤ → ℂ) (-k) = η * (a : ℤ → ℂ) k := by
  unfold reflEig
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  constructor
  · intro h k
    have h1 := congrArg (fun b : twisted m σ => (b : ℤ → ℂ) k) h
    simpa [twistedRefl_apply] using h1
  · intro h
    apply Subtype.ext
    funext k
    simp [twistedRefl_apply, h k]

theorem mem_halfReflEig {m : ℕ} {σ : ℂ} {hσ : σ * σ = 1} {η : ℂ} {a : twisted m σ} :
    a ∈ halfReflEig m σ hσ η ↔ ∀ k, (a : ℤ → ℂ) (-k - 1) = η * (a : ℤ → ℂ) k := by
  unfold halfReflEig
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  constructor
  · intro h k
    have h1 := congrArg (fun b : twisted m σ => (b : ℤ → ℂ) k) h
    simpa [twistedHalfRefl_apply] using h1
  · intro h
    apply Subtype.ext
    funext k
    simp [twistedHalfRefl_apply, h k]

/-! ### The polynomials of parity `n` and degree `≤ n` -/

/-- `∑ᵢ tᵢ X^{n−2i}`, `i = 0, …, k`. -/
noncomputable def parityPoly (n k : ℕ) (t : Fin (k + 1) → ℂ) : ℂ[X] :=
  ∑ i, t i • X ^ (n - 2 * (i : ℕ))

theorem parityPoly_add (n k : ℕ) (t s : Fin (k + 1) → ℂ) :
    parityPoly n k (t + s) = parityPoly n k t + parityPoly n k s := by
  simp [parityPoly, add_smul, Finset.sum_add_distrib]

theorem parityPoly_smul (n k : ℕ) (r : ℂ) (t : Fin (k + 1) → ℂ) :
    parityPoly n k (r • t) = r • parityPoly n k t := by
  simp [parityPoly, Finset.smul_sum, smul_smul]

theorem parityPoly_natDegree (n k : ℕ) (t : Fin (k + 1) → ℂ) :
    (parityPoly n k t).natDegree ≤ n := by
  unfold parityPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine (natDegree_smul_le _ _).trans ?_
  rw [natDegree_X_pow]
  omega

theorem parityPoly_coeff (n k : ℕ) (hk : 2 * k ≤ n) (t : Fin (k + 1) → ℂ) (i : Fin (k + 1)) :
    (parityPoly n k t).coeff (n - 2 * (i : ℕ)) = t i := by
  unfold parityPoly
  rw [finsetSum_coeff, Finset.sum_eq_single i]
  · simp [coeff_X_pow]
  · intro j _ hji
    have hne : n - 2 * (i : ℕ) ≠ n - 2 * (j : ℕ) := by
      intro h
      apply hji
      ext
      have := j.isLt
      have := i.isLt
      omega
    simp [coeff_X_pow, hne]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem parityPoly_ne_zero (n k : ℕ) (hk : 2 * k ≤ n) {t : Fin (k + 1) → ℂ} (ht : t ≠ 0) :
    parityPoly n k t ≠ 0 := by
  intro h0
  apply ht
  funext i
  have h1 := parityPoly_coeff n k hk t i
  rw [h0, coeff_zero] at h1
  exact h1.symm

theorem parityPoly_comp (n k : ℕ) (hk : 2 * k ≤ n) (t : Fin (k + 1) → ℂ) :
    (parityPoly n k t).comp (-X) = (-1 : ℂ) ^ n • parityPoly n k t := by
  apply Polynomial.funext
  intro z
  simp only [parityPoly, eval_comp, eval_neg, eval_X, eval_smul, eval_finsetSum, smul_eq_mul,
    eval_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : 2 * (i : ℕ) ≤ n := by
    have := i.isLt
    omega
  have h1 : (-1 : ℂ) ^ n = (-1) ^ (n - 2 * (i : ℕ)) := by
    conv_lhs => rw [show n = (n - 2 * (i : ℕ)) + 2 * (i : ℕ) by omega, pow_add, pow_mul]
    simp
  rw [neg_pow, h1]
  ring

/-! ### The rectangular case -/

theorem area_period {α β : ℝ} (hβ : 0 < β) {p q : ℕ} (hq : 0 < q)
    (harea : α * β = (p : ℝ) / q) : α * q = p / β := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [eq_div_iff hβ.ne']
  calc α * q * β = α * β * q := by ring
    _ = p := by rw [harea, div_mul_cancel₀ _ hq'.ne']

/-- The parameter family of sampling maps, restricted to the eigenspaces. -/
noncomputable def sampleFamily (c : ℂ) (hc : 0 < c.re) {α β : ℝ} (x : ℝ) (hβ : β ≠ 0)
    {p q : ℕ} (hp : 0 < p) {σ : ℂ} (hσ : σ * σ = 1) (hαq : α * q = p / β) (n k : ℕ)
    (Ein : Submodule ℂ (twisted p σ)) (Eout : Submodule ℂ (twisted q σ))
    (hmem : ∀ t : Fin (k + 1) → ℂ, ∀ a ∈ Ein,
      twMap c hc (parityPoly n k t) x hβ hp hσ hαq a ∈ Eout) :
    (Fin (k + 1) → ℂ) →ₗ[ℂ] Ein →ₗ[ℂ] Eout where
  toFun t := LinearMap.codRestrict Eout ((twMap c hc (parityPoly n k t) x hβ hp hσ hαq).comp
    Ein.subtype) fun a => hmem t a a.2
  map_add' t s := by
    ext a : 1
    apply Subtype.ext
    apply Subtype.ext
    show sampleMap c hc (parityPoly n k (t + s)) α β x hβ hp hσ (a : twisted p σ) =
      sampleMap c hc (parityPoly n k t) α β x hβ hp hσ (a : twisted p σ) +
        sampleMap c hc (parityPoly n k s) α β x hβ hp hσ (a : twisted p σ)
    rw [parityPoly_add, sampleMap_add_poly]
  map_smul' r t := by
    ext a : 1
    apply Subtype.ext
    apply Subtype.ext
    show sampleMap c hc (parityPoly n k (r • t)) α β x hβ hp hσ (a : twisted p σ) =
      r • sampleMap c hc (parityPoly n k t) α β x hβ hp hσ (a : twisted p σ)
    rw [parityPoly_smul, sampleMap_smul_poly]

theorem sampleFamily_val (c : ℂ) (hc : 0 < c.re) {α β : ℝ} (x : ℝ) (hβ : β ≠ 0)
    {p q : ℕ} (hp : 0 < p) {σ : ℂ} (hσ : σ * σ = 1) (hαq : α * q = p / β) (n k : ℕ)
    (Ein : Submodule ℂ (twisted p σ)) (Eout : Submodule ℂ (twisted q σ)) (hmem)
    (t : Fin (k + 1) → ℂ) (a : Ein) :
    (((sampleFamily c hc x hβ hp hσ hαq n k Ein Eout hmem t a : Eout) : twisted q σ) : ℤ → ℂ) =
      sampleMap c hc (parityPoly n k t) α β x hβ hp hσ (a : twisted p σ) := rfl

/-- The common conclusion: a kernel of the sampling family is a bounded kernel, so not a frame. -/
theorem not_frame_of_family_kernel (hBK : BoundedKernelCriterion) {c : ℂ} (hc : 0 < c.re)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) {p q : ℕ} (hp : 0 < p) {σ : ℂ}
    (hσ : σ * σ = 1) (hαq : α * q = p / β) (n k : ℕ) (hk : 2 * k ≤ n)
    (Ein : Submodule ℂ (twisted p σ)) (Eout : Submodule ℂ (twisted q σ)) (hmem)
    {t : Fin (k + 1) → ℂ} (ht : t ≠ 0) {a : Ein} (ha : a ≠ 0)
    (hz : sampleFamily c hc x hβ.ne' hp hσ hαq n k Ein Eout hmem t a = 0) :
    ¬ IsFrame (fun _ : Unit => polyGauss c (parityPoly n k t))
      (Lattice.rect α β hα.ne' hβ.ne') := by
  intro hfr
  have hP := parityPoly_ne_zero n k hk ht
  have hker : IsBoundedKernel c (fun _ : Unit => parityPoly n k t) α β x
      ((a : twisted p σ) : ℤ → ℂ) := by
    refine ⟨⟨_, twisted_bounded hp hσ (a : twisted p σ).2⟩, fun _ j => ?_⟩
    have h1 := congrArg (fun b : Eout => ((b : twisted q σ) : ℤ → ℂ) j) hz
    have h2 : sampleMap c hc (parityPoly n k t) α β x hβ.ne' hp hσ (a : twisted p σ) j = 0 := by
      simpa [sampleFamily_val] using h1
    exact h2
  have h0 := (hBK Unit c hc (fun _ => parityPoly n k t) ⟨(), hP⟩ α β hα hβ).mp hfr x _ hker
  apply ha
  apply Subtype.ext
  apply Subtype.ext
  exact h0

theorem one_le_eigDim_refl (p : ℕ) (hp : 0 < p) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hodd : σ = -1 → p % 2 = 1) : 1 ≤ eigDim p 1 (reflTrace p σ) := by
  simp only [eigDim, reflTrace]
  rcases hσ with rfl | rfl
  · split_ifs <;> omega
  · have := hodd rfl
    split_ifs <;> omega

/-- Theorem C on `αℤ × βℤ` for `n = q − p = 2k` (`x = α/2`, `σ = −1`, `η = 1`). -/
theorem theoremC_rect_even (hBK : BoundedKernelCriterion) (hL : Lemma51) {c : ℂ}
    (hc : 0 < c.re) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {p q k : ℕ} (hp : 0 < p)
    (hpodd : p % 2 = 1) (hq : q = p + 2 * k) (harea : α * β = (p : ℝ) / q) :
    ∃ P : ℂ[X], P ≠ 0 ∧ P.natDegree ≤ 2 * k ∧ P.comp (-X) = (-1 : ℂ) ^ (2 * k) • P ∧
      ¬ IsFrame (fun _ : Unit => polyGauss c P) (Lattice.rect α β hα.ne' hβ.ne') := by
  have hq0 : 0 < q := by omega
  have hαq := area_period hβ hq0 harea
  have hσ : ((-1 : ℤ) : ℂ) * ((-1 : ℤ) : ℂ) = 1 := by norm_num
  have hfp := twisted_finiteDimensional hp (sigma_ne_zero hσ)
  have hfq := twisted_finiteDimensional hq0 (sigma_ne_zero hσ)
  let Ein := reflEig p ((-1 : ℤ) : ℂ) hσ ((1 : ℤ) : ℂ)
  let Eout := halfReflEig q ((-1 : ℤ) : ℂ) hσ ((1 : ℤ) : ℂ)
  have hdin : (finrank ℂ Ein : ℤ) = eigDim p 1 (reflTrace p (-1)) :=
    finrank_eigenspace_twistedRefl hp (-1) 1 (Or.inr rfl) (Or.inl rfl)
  have hdout : (finrank ℂ Eout : ℤ) = eigDim q 1 (halfReflTrace q (-1)) :=
    finrank_eigenspace_twistedHalfRefl hq0 (-1) 1 (Or.inr rfl) (Or.inl rfl)
  obtain ⟨-, -, hcnt⟩ := theoremC_counts_even p k hpodd
  have hm1 := one_le_eigDim_refl p hp (-1) (Or.inr rfl) fun _ => hpodd
  subst hq
  have hm : 1 ≤ finrank ℂ Ein := by omega
  have hB : finrank ℂ Eout = finrank ℂ Ein + k - 1 := by omega
  have hmem : ∀ t : Fin (k + 1) → ℂ, ∀ a ∈ Ein,
      twMap c hc (parityPoly (2 * k) k t) (α / 2) hβ.ne' hp hσ hαq a ∈ Eout := by
    intro t a ha
    refine mem_halfReflEig.mpr fun j => ?_
    have hpar := parityPoly_comp (2 * k) k le_rfl t
    have hin : ∀ k', (a : ℤ → ℂ) (-k') = ((1 : ℤ) : ℂ) * (a : ℤ → ℂ) k' := mem_reflEig.mp ha
    rw [twMap_val, sampleMap_apply, sampleMap_apply,
      show α / 2 + α * ((-j - 1 : ℤ) : ℝ) = -(α / 2 + α * (j : ℝ)) by push_cast; ring,
      gaussSeries_neg hpar hin]
    rw [pow_mul]
    norm_num
  let F := sampleFamily c hc (α / 2) hβ.ne' hp hσ hαq (2 * k) k Ein Eout hmem
  obtain ⟨t, ht, a, ha, hz⟩ := exists_pencil_kernel (A := Ein) (B := Eout) hL hm rfl hB F
  exact ⟨parityPoly (2 * k) k t, parityPoly_ne_zero _ k le_rfl ht,
    parityPoly_natDegree _ k t, parityPoly_comp _ k le_rfl t,
    not_frame_of_family_kernel hBK hc hα hβ (α / 2) hp hσ hαq (2 * k) k le_rfl Ein Eout hmem
      ht ha hz⟩

/-- Theorem C on `αℤ × βℤ` for `n = q − p = 2k + 1` (`x = 0`, `σ = η = 1`). -/
theorem theoremC_rect_odd (hBK : BoundedKernelCriterion) (hL : Lemma51) {c : ℂ}
    (hc : 0 < c.re) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {p q k : ℕ} (hp : 0 < p)
    (hq : q = p + 2 * k + 1) (harea : α * β = (p : ℝ) / q) :
    ∃ P : ℂ[X], P ≠ 0 ∧ P.natDegree ≤ 2 * k + 1 ∧
      P.comp (-X) = (-1 : ℂ) ^ (2 * k + 1) • P ∧
      ¬ IsFrame (fun _ : Unit => polyGauss c P) (Lattice.rect α β hα.ne' hβ.ne') := by
  have hq0 : 0 < q := by omega
  have hαq := area_period hβ hq0 harea
  have hσ : ((1 : ℤ) : ℂ) * ((1 : ℤ) : ℂ) = 1 := by norm_num
  have hfp := twisted_finiteDimensional hp (sigma_ne_zero hσ)
  have hfq := twisted_finiteDimensional hq0 (sigma_ne_zero hσ)
  let Ein := reflEig p ((1 : ℤ) : ℂ) hσ ((1 : ℤ) : ℂ)
  let Eout := reflEig q ((1 : ℤ) : ℂ) hσ ((-1 : ℤ) : ℂ)
  have hdin : (finrank ℂ Ein : ℤ) = eigDim p 1 (reflTrace p 1) :=
    finrank_eigenspace_twistedRefl hp 1 1 (Or.inl rfl) (Or.inl rfl)
  have hdout : (finrank ℂ Eout : ℤ) = eigDim q (-1) (reflTrace q 1) :=
    finrank_eigenspace_twistedRefl hq0 1 (-1) (Or.inl rfl) (Or.inr rfl)
  have hcnt := theoremC_counts_odd p k
  have hm1 := one_le_eigDim_refl p hp 1 (Or.inl rfl) fun h => absurd h (by norm_num)
  subst hq
  have hm : 1 ≤ finrank ℂ Ein := by omega
  have hB : finrank ℂ Eout = finrank ℂ Ein + k - 1 := by omega
  have hmem : ∀ t : Fin (k + 1) → ℂ, ∀ a ∈ Ein,
      twMap c hc (parityPoly (2 * k + 1) k t) 0 hβ.ne' hp hσ hαq a ∈ Eout := by
    intro t a ha
    refine mem_reflEig.mpr fun j => ?_
    have hpar := parityPoly_comp (2 * k + 1) k (by omega) t
    have hin : ∀ k', (a : ℤ → ℂ) (-k') = ((1 : ℤ) : ℂ) * (a : ℤ → ℂ) k' := mem_reflEig.mp ha
    rw [twMap_val, sampleMap_apply, sampleMap_apply,
      show (0 : ℝ) + α * ((-j : ℤ) : ℝ) = -(0 + α * (j : ℝ)) by push_cast; ring,
      gaussSeries_neg hpar hin]
    rw [pow_succ, pow_mul]
    norm_num
  let F := sampleFamily c hc 0 hβ.ne' hp hσ hαq (2 * k + 1) k Ein Eout hmem
  obtain ⟨t, ht, a, ha, hz⟩ := exists_pencil_kernel (A := Ein) (B := Eout) hL hm rfl hB F
  exact ⟨parityPoly (2 * k + 1) k t, parityPoly_ne_zero _ k (by omega) ht,
    parityPoly_natDegree _ k t, parityPoly_comp _ k (by omega) t,
    not_frame_of_family_kernel hBK hc hα hβ 0 hp hσ hαq (2 * k + 1) k (by omega) Ein Eout hmem
      ht ha hz⟩

/-! ### Transfer to every lattice -/

theorem degParity_comp_neg {T : ℂ[X] ≃ₗ[ℂ] ℂ[X]} (hT : IsDegreeParityPreserving T) (P : ℂ[X]) :
    T (P.comp (-X)) = (T P).comp (-X) := by
  have hRR : (P.comp (-X)).comp (-X) = P := by
    rw [comp_assoc, neg_comp, X_comp, neg_neg, comp_X]
  have he : ((1 / 2 : ℂ) • (P + P.comp (-X))).comp (-X) = (1 / 2 : ℂ) • (P + P.comp (-X)) := by
    rw [smul_comp, add_comp, hRR, add_comm]
  have ho : ((1 / 2 : ℂ) • (P - P.comp (-X))).comp (-X) =
      -((1 / 2 : ℂ) • (P - P.comp (-X))) := by
    rw [smul_comp, sub_comp, hRR, ← smul_neg, neg_sub]
  have h1 := hT.2.1 _ he
  have h2 := hT.2.2 _ ho
  calc T (P.comp (-X))
      = T ((1 / 2 : ℂ) • (P + P.comp (-X)) - (1 / 2 : ℂ) • (P - P.comp (-X))) := by
        congr 1
        module
    _ = T ((1 / 2 : ℂ) • (P + P.comp (-X))) - T ((1 / 2 : ℂ) • (P - P.comp (-X))) := map_sub _ _ _
    _ = (T ((1 / 2 : ℂ) • (P + P.comp (-X)))).comp (-X) +
          (T ((1 / 2 : ℂ) • (P - P.comp (-X)))).comp (-X) := by
        rw [h1, h2, sub_eq_add_neg]
    _ = (T ((1 / 2 : ℂ) • (P + P.comp (-X))) + T ((1 / 2 : ℂ) • (P - P.comp (-X)))).comp (-X) :=
        add_comp.symm
    _ = (T P).comp (-X) := by
        rw [← map_add]
        congr 2
        module

theorem degParity_symm_parity {T : ℂ[X] ≃ₗ[ℂ] ℂ[X]} (hT : IsDegreeParityPreserving T)
    {P' : ℂ[X]} {s : ℂ} (h : P'.comp (-X) = s • P') :
    (T.symm P').comp (-X) = s • T.symm P' := by
  apply T.injective
  rw [degParity_comp_neg hT, map_smul, LinearEquiv.apply_symm_apply]
  exact h

/-- **Theorem C** (parity-refined endpoint sharpness), conditional on Lemma 5.1, Lemma 2.1 and
metaplectic covariance: for reduced `p/q < 1`, `n = q − p`, `ℜc > 0` and any lattice `Λ` of area
`p/q`, some nonzero `P` of degree `≤ n` with `P(−X) = (−1)ⁿ P` gives no frame. -/
theorem theoremC (hBK : BoundedKernelCriterion) (hMC : MetaplecticCovariance) (hL : Lemma51)
    {c : ℂ} (hc : 0 < c.re) {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (Λ : Lattice) (harea : Λ.area = (p : ℝ) / q) :
    ∃ P : ℂ[X], P ≠ 0 ∧ P.natDegree ≤ q - p ∧ P.comp (-X) = (-1 : ℂ) ^ (q - p) • P ∧
      ¬ IsFrame (fun _ : Unit => polyGauss c P) Λ := by
  obtain ⟨α, β, hα, hβ, c', T, hab, hc', hT, hiff⟩ := hMC Λ c hc
  rw [harea] at hab
  have hrect : ∃ P' : ℂ[X], P' ≠ 0 ∧ P'.natDegree ≤ q - p ∧
      P'.comp (-X) = (-1 : ℂ) ^ (q - p) • P' ∧
      ¬ IsFrame (fun _ : Unit => polyGauss c' P') (Lattice.rect α β hα.ne' hβ.ne') := by
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (q - p)
    · have hpodd : p % 2 = 1 := by
        by_contra hpe
        have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
        have h2q : 2 ∣ q := by
          have : q = p + 2 * k := by omega
          rw [this]
          exact dvd_add h2p (dvd_mul_right 2 k)
        have h21 := Nat.dvd_gcd h2p h2q
        rw [Nat.Coprime.gcd_eq_one hcop] at h21
        omega
      rw [hk]
      exact theoremC_rect_even hBK hL hc' hα hβ hp hpodd (by omega) hab
    · rw [hk]
      exact theoremC_rect_odd hBK hL hc' hα hβ hp (by omega) hab
  obtain ⟨P', hP'0, hdeg, hpar, hnf⟩ := hrect
  refine ⟨T.symm P', ?_, ?_, degParity_symm_parity hT hpar, ?_⟩
  · intro h0
    apply hP'0
    rw [← T.apply_symm_apply P', h0, map_zero]
  · have h1 := hT.1 (T.symm P')
    rw [LinearEquiv.apply_symm_apply] at h1
    omega
  · intro hfr
    apply hnf
    have h2 := (hiff Unit (fun _ => T.symm P')).mp hfr
    simp only [LinearEquiv.apply_symm_apply] at h2
    exact h2

/-- The rational half of Theorem A's sufficiency (roadmap F2, not proved), as a named hypothesis:
a nonzero polynomial–Gaussian of degree `< q − p` generates a frame at reduced area `p/q < 1`. -/
def RationalSufficiency : Prop :=
  ∀ (c : ℂ), 0 < c.re → ∀ (P : ℂ[X]), P ≠ 0 → ∀ (Λ : Lattice) (p q : ℕ), 0 < p → p < q →
    Nat.Coprime p q → Λ.area = (p : ℝ) / q → P.natDegree < q - p →
      IsFrame (fun _ : Unit => polyGauss c P) Λ

/-- **Theorem C** with the degree exactly `n = q − p`, as stated in the paper; the exactness uses
`RationalSufficiency` (Section 3 of the paper), as the paper's proof does. -/
theorem theoremC_exact (hBK : BoundedKernelCriterion) (hMC : MetaplecticCovariance)
    (hL : Lemma51) (hS : RationalSufficiency) {c : ℂ} (hc : 0 < c.re) {p q : ℕ} (hp : 0 < p)
    (hpq : p < q) (hcop : Nat.Coprime p q) (Λ : Lattice) (harea : Λ.area = (p : ℝ) / q) :
    ∃ P : ℂ[X], P.natDegree = q - p ∧ P.comp (-X) = (-1 : ℂ) ^ (q - p) • P ∧
      ¬ IsFrame (fun _ : Unit => polyGauss c P) Λ := by
  obtain ⟨P, hP0, hdeg, hpar, hnf⟩ := theoremC hBK hMC hL hc hp hpq hcop Λ harea
  refine ⟨P, ?_, hpar, hnf⟩
  by_contra hne
  exact hnf (hS c hc P hP0 Λ p q hp hpq hcop harea (lt_of_le_of_ne hdeg hne))

end Frames
