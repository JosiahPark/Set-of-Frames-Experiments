import FramesAudit.ParityCounts

/-!
# C1–C2. Reflections on twisted periodic sequences

Roadmap items C1 and C2. For `σ ∈ {1, −1}` and `m ≥ 1`, §5 of the paper works on the space
`twisted m σ` of sequences `c : ℤ → ℂ` with `c (k + m) = σ c k`, and on two involutions of it:
the reflection `c ↦ c(−·)` and the half-period reflection `y_j ↦ y_{−j−1}`.

Proved here:

* `two_mul_finrank_eigenspace`: an involution `T` of a finite-dimensional complex space `V` has
  `η`-eigenspace (`η = ±1`) of dimension `(dim V + η tr T)/2`.
* `finrank_twisted`: `dim twisted m σ = m` (restriction to `0, …, m−1` is a linear isomorphism).
* `trace_twistedRefl`: the reflection has trace `t_m(σ) = reflTrace m σ` (`1` for `m` odd,
  `1 + σ` for `m` even).
* `trace_twistedHalfRefl`: the half-period reflection has trace `t̃_m(σ) = halfReflTrace m σ`
  (`σ` for `m` odd, `0` for `m` even).
* `finrank_eigenspace_twistedRefl`, `finrank_eigenspace_twistedHalfRefl`: their `η`-eigenspaces
  have dimension `eigDim m η t = (m + η t)/2` with these traces.

So the definitions `reflTrace`, `halfReflTrace` and `eigDim` used in `ParityCounts.lean` (C3–C4)
are now the actual traces and eigenspace dimensions.

What this file does NOT prove: how these spaces enter the frame argument of §5 (the bounded
kernel of Lemma 2.1), Lemma 5.1 in general, or any frame statement.
-/

open Module

namespace Frames

/-! ### Involutions -/

/-- An involution `T` of a finite-dimensional complex space has `η`-eigenspace of dimension
`(dim V + η tr T)/2`, for `η = ±1`. -/
theorem two_mul_finrank_eigenspace {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) (hT : ∀ v, T (T v) = v) (η : ℂ)
    (hη : η = 1 ∨ η = -1) :
    (2 * (finrank ℂ (LinearMap.ker (T - η • LinearMap.id)) : ℂ))
      = finrank ℂ V + η * LinearMap.trace ℂ V T := by
  let P : V →ₗ[ℂ] V := (2 : ℂ)⁻¹ • (LinearMap.id + η • T)
  have hPv : ∀ v, P v = (2 : ℂ)⁻¹ • (v + η • T v) := fun v => rfl
  have hPP : IsIdempotentElem P := by
    apply LinearMap.ext
    intro v
    show P (P v) = P v
    rw [hPv, hPv, map_smul, map_add, map_smul, hT]
    rcases hη with rfl | rfl <;> module
  have hrange : LinearMap.range P = LinearMap.ker (T - η • LinearMap.id) := by
    ext v
    rw [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply]
    constructor
    · rintro ⟨w, rfl⟩
      rw [hPv, map_smul, map_add, map_smul, hT]
      rcases hη with rfl | rfl <;> module
    · intro h
      have hTv : T v = η • v := sub_eq_zero.mp h
      refine ⟨v, ?_⟩
      rw [hPv, hTv]
      rcases hη with rfl | rfl <;> module
  have h1 : LinearMap.trace ℂ V P = (finrank ℂ (LinearMap.range P) : ℂ) :=
    (LinearMap.IsIdempotentElem.isProj_range P hPP).trace
  have h2 : LinearMap.trace ℂ V P
      = (2 : ℂ)⁻¹ * (finrank ℂ V + η * LinearMap.trace ℂ V T) := by
    show LinearMap.trace ℂ V ((2 : ℂ)⁻¹ • (LinearMap.id + η • T)) = _
    rw [map_smul, map_add, map_smul, LinearMap.trace_id, smul_eq_mul, smul_eq_mul]
  rw [← hrange]
  linear_combination 2 * h2 - 2 * h1

/-- The trace of an endomorphism of `Fin m → ℂ` is the sum of its diagonal entries. -/
theorem trace_pi_eq_sum {m : ℕ} (f : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    LinearMap.trace ℂ (Fin m → ℂ) f = ∑ j : Fin m, f (Pi.single j 1) j := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin m)), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]

/-! ### Twisted periodic sequences -/

/-- Sequences with `c (k + m) = σ c k`. -/
def twisted (m : ℕ) (σ : ℂ) : Submodule ℂ (ℤ → ℂ) where
  carrier := {c | ∀ k : ℤ, c (k + m) = σ * c k}
  add_mem' := by
    intro a b ha hb k
    simp only [Set.mem_setOf_eq] at ha hb
    simp only [Pi.add_apply]
    rw [ha, hb]
    ring
  zero_mem' := by
    intro k
    simp
  smul_mem' := by
    intro a c hc k
    simp only [Set.mem_setOf_eq] at hc
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hc]
    ring

theorem mem_twisted {m : ℕ} {σ : ℂ} {c : ℤ → ℂ} :
    c ∈ twisted m σ ↔ ∀ k : ℤ, c (k + m) = σ * c k := Iff.rfl

theorem twisted_shift {m : ℕ} {σ : ℂ} (hσ : σ ≠ 0) {c : ℤ → ℂ} (hc : c ∈ twisted m σ)
    (j n : ℤ) : c (j + m * n) = σ ^ n * c j := by
  induction n with
  | zero => simp
  | succ i ih =>
    have h := mem_twisted.mp hc (j + m * i)
    rw [show j + (m : ℤ) * ((i : ℤ) + 1) = j + m * i + m by ring, h, ih, zpow_add_one₀ hσ]
    ring
  | pred i ih =>
    have h := mem_twisted.mp hc (j + m * (-(i : ℤ) - 1))
    rw [show j + (m : ℤ) * (-(i : ℤ) - 1) + m = j + m * (-(i : ℤ)) by ring, ih] at h
    have hx : c (j + m * (-(i : ℤ) - 1)) = σ⁻¹ * (σ ^ (-(i : ℤ)) * c j) := by
      rw [h, ← mul_assoc, inv_mul_cancel₀ hσ, one_mul]
    rw [hx, zpow_sub_one₀ hσ]
    ring

/-- The residue of `k` modulo `m`, as an element of `Fin m`. -/
def resIdx {m : ℕ} (hm : 0 < m) (k : ℤ) : Fin m :=
  ⟨(k % m).toNat, by
    have h0 : (0 : ℤ) ≤ k % m := Int.emod_nonneg k (by exact_mod_cast hm.ne')
    have h1 : k % m < m := Int.emod_lt_of_pos k (by exact_mod_cast hm)
    omega⟩

theorem resIdx_coe {m : ℕ} (hm : 0 < m) (k : ℤ) : ((resIdx hm k : ℕ) : ℤ) = k % m := by
  have h0 : (0 : ℤ) ≤ k % m := Int.emod_nonneg k (by exact_mod_cast hm.ne')
  simp only [resIdx]
  omega

theorem twisted_decomp {m : ℕ} (hm : 0 < m) {σ : ℂ} (hσ : σ ≠ 0) {c : ℤ → ℂ}
    (hc : c ∈ twisted m σ) (k : ℤ) : c k = σ ^ (k / m) * c ((resIdx hm k : ℕ) : ℤ) := by
  rw [resIdx_coe, ← twisted_shift hσ hc]
  first
    | rw [Int.emod_add_mul_ediv]
    | exact congrArg c (Int.emod_add_mul_ediv k m).symm

/-- Restriction to `0, …, m − 1`. -/
def twistedRes (m : ℕ) (σ : ℂ) : twisted m σ →ₗ[ℂ] (Fin m → ℂ) where
  toFun c := fun i => (c : ℤ → ℂ) ((i : ℕ) : ℤ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem twistedRes_apply (m : ℕ) (σ : ℂ) (c : twisted m σ) (i : Fin m) :
    twistedRes m σ c i = (c : ℤ → ℂ) ((i : ℕ) : ℤ) := rfl

theorem twistedRes_injective {m : ℕ} (hm : 0 < m) {σ : ℂ} (hσ : σ ≠ 0) :
    Function.Injective (twistedRes m σ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  apply Subtype.ext
  funext k
  have h := congrFun hc (resIdx hm k)
  rw [twistedRes_apply, Pi.zero_apply] at h
  rw [twisted_decomp hm hσ c.2 k, h, mul_zero]
  rfl

/-- The extension of `v : Fin m → ℂ` to a twisted sequence. -/
noncomputable def twistedExt {m : ℕ} (hm : 0 < m) (σ : ℂ) (v : Fin m → ℂ) : ℤ → ℂ :=
  fun k => σ ^ (k / m) * v (resIdx hm k)

theorem twistedExt_mem {m : ℕ} (hm : 0 < m) {σ : ℂ} (hσ : σ ≠ 0) (v : Fin m → ℂ) :
    twistedExt hm σ v ∈ twisted m σ := by
  rw [mem_twisted]
  intro k
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hdiv : (k + m) / m = k / m + 1 := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hm']
  have hidx : resIdx hm (k + m) = resIdx hm k := by
    apply Fin.ext
    have h1 := resIdx_coe hm (k + m)
    have h2 := resIdx_coe hm k
    have hmod : (k + (m : ℤ)) % m = k % m := by
      first
        | simp
        | rw [show k + (m : ℤ) = k + m * 1 by ring, Int.add_mul_emod_self_left]
    rw [hmod] at h1
    omega
  simp only [twistedExt]
  rw [hdiv, hidx, zpow_add_one₀ hσ]
  ring

theorem twistedRes_surjective {m : ℕ} (hm : 0 < m) {σ : ℂ} (hσ : σ ≠ 0) :
    Function.Surjective (twistedRes m σ) := by
  intro v
  refine ⟨⟨twistedExt hm σ v, twistedExt_mem hm hσ v⟩, ?_⟩
  funext i
  rw [twistedRes_apply]
  show σ ^ (((i : ℕ) : ℤ) / m) * v (resIdx hm ((i : ℕ) : ℤ)) = v i
  have hi : ((i : ℕ) : ℤ) < m := by exact_mod_cast i.2
  have hi0 : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := by positivity
  have hdiv : ((i : ℕ) : ℤ) / m = 0 := Int.ediv_eq_zero_of_lt hi0 hi
  have hidx : resIdx hm ((i : ℕ) : ℤ) = i := by
    apply Fin.ext
    have h := resIdx_coe hm ((i : ℕ) : ℤ)
    rw [Int.emod_eq_of_lt hi0 hi] at h
    omega
  rw [hdiv, hidx, zpow_zero, one_mul]

/-- Restriction is a linear isomorphism `twisted m σ ≃ ℂᵐ`. -/
noncomputable def twistedEquiv {m : ℕ} (hm : 0 < m) {σ : ℂ} (hσ : σ ≠ 0) :
    twisted m σ ≃ₗ[ℂ] (Fin m → ℂ) :=
  LinearEquiv.ofBijective (twistedRes m σ) ⟨twistedRes_injective hm hσ, twistedRes_surjective hm hσ⟩

theorem twistedEquiv_apply {m : ℕ} (hm : 0 < m) {σ : ℂ} (hσ : σ ≠ 0) (c : twisted m σ)
    (i : Fin m) : twistedEquiv hm hσ c i = (c : ℤ → ℂ) ((i : ℕ) : ℤ) := rfl

/-- C1: the space of `σ`-twisted `m`-periodic sequences has dimension `m`. -/
theorem finrank_twisted {m : ℕ} (hm : 0 < m) {σ : ℂ} (hσ : σ ≠ 0) :
    finrank ℂ (twisted m σ) = m := by
  rw [(twistedEquiv hm hσ).finrank_eq, finrank_fin_fun]

theorem twisted_finiteDimensional {m : ℕ} (hm : 0 < m) {σ : ℂ} (hσ : σ ≠ 0) :
    FiniteDimensional ℂ (twisted m σ) :=
  LinearEquiv.finiteDimensional (twistedEquiv hm hσ).symm

/-! ### The two reflections -/

/-- The reflection `c ↦ c(−·)` (needs `σ² = 1`). -/
def twistedRefl (m : ℕ) (σ : ℂ) (hσ : σ * σ = 1) : twisted m σ →ₗ[ℂ] twisted m σ where
  toFun c := ⟨fun k => (c : ℤ → ℂ) (-k), by
    rw [mem_twisted]
    intro k
    have h := mem_twisted.mp c.2 (-k - m)
    rw [show -k - (m : ℤ) + m = -k by ring] at h
    rw [show -(k + (m : ℤ)) = -k - m by ring, h, ← mul_assoc, hσ, one_mul]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The half-period reflection `y_j ↦ y_{−j−1}` (needs `σ² = 1`). -/
def twistedHalfRefl (m : ℕ) (σ : ℂ) (hσ : σ * σ = 1) : twisted m σ →ₗ[ℂ] twisted m σ where
  toFun c := ⟨fun k => (c : ℤ → ℂ) (-k - 1), by
    rw [mem_twisted]
    intro k
    have h := mem_twisted.mp c.2 (-k - 1 - m)
    rw [show -k - 1 - (m : ℤ) + m = -k - 1 by ring] at h
    rw [show -(k + (m : ℤ)) - 1 = -k - 1 - m by ring, h, ← mul_assoc, hσ, one_mul]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem twistedRefl_apply (m : ℕ) (σ : ℂ) (hσ : σ * σ = 1) (c : twisted m σ) (k : ℤ) :
    (twistedRefl m σ hσ c : ℤ → ℂ) k = (c : ℤ → ℂ) (-k) := rfl

theorem twistedHalfRefl_apply (m : ℕ) (σ : ℂ) (hσ : σ * σ = 1) (c : twisted m σ) (k : ℤ) :
    (twistedHalfRefl m σ hσ c : ℤ → ℂ) k = (c : ℤ → ℂ) (-k - 1) := rfl

theorem twistedRefl_invol (m : ℕ) (σ : ℂ) (hσ : σ * σ = 1) (c : twisted m σ) :
    twistedRefl m σ hσ (twistedRefl m σ hσ c) = c := by
  apply Subtype.ext
  funext k
  rw [twistedRefl_apply, twistedRefl_apply, neg_neg]

theorem twistedHalfRefl_invol (m : ℕ) (σ : ℂ) (hσ : σ * σ = 1) (c : twisted m σ) :
    twistedHalfRefl m σ hσ (twistedHalfRefl m σ hσ c) = c := by
  apply Subtype.ext
  funext k
  rw [twistedHalfRefl_apply, twistedHalfRefl_apply, show -(-k - 1) - 1 = k by ring]

/-! ### Traces -/

theorem sigma_ne_zero {σ : ℂ} (hσ : σ * σ = 1) : σ ≠ 0 := by
  rintro rfl
  simp at hσ

theorem sigma_inv {σ : ℂ} (hσ : σ * σ = 1) : σ⁻¹ = σ := by
  exact inv_eq_of_mul_eq_one_left hσ

/-- Values of a twisted sequence at `−j` and `−j − 1` for `0 ≤ j < m`, in terms of its values on
`0, …, m − 1`. -/
theorem twisted_neg {m : ℕ} {σ : ℂ} (hσ : σ * σ = 1) {c : ℤ → ℂ} (hc : c ∈ twisted m σ)
    (k : ℤ) : c (k - m) = σ * c k := by
  have h := mem_twisted.mp hc (k - m)
  rw [show k - (m : ℤ) + m = k by ring] at h
  rw [h, ← mul_assoc, hσ, one_mul]

/-- The diagonal sum for a trace computed in the coordinates `0, …, m − 1`. -/
theorem sum_fin_indicator {m : ℕ} (a : ℕ) (x : ℂ) :
    ∑ j : Fin m, (if (j : ℕ) = a then x else 0) = if a < m then x else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j = a then x else 0) m, Finset.sum_ite_eq']
  simp only [Finset.mem_range]

/-- C1: the trace of the reflection `c ↦ c(−·)` is `t_m(σ)`. -/
theorem trace_twistedRefl {m : ℕ} (hm : 0 < m) (σ : ℤ) (hσ1 : σ = 1 ∨ σ = -1) :
    LinearMap.trace ℂ (twisted m σ) (twistedRefl m σ (by rcases hσ1 with rfl | rfl <;> norm_num))
      = (reflTrace m σ : ℂ) := by
  have hσ : (σ : ℂ) * σ = 1 := by rcases hσ1 with rfl | rfl <;> norm_num
  have hσ0 := sigma_ne_zero hσ
  rw [← LinearMap.trace_conj' _ (twistedEquiv hm hσ0), trace_pi_eq_sum]
  have hdiag : ∀ j : Fin m, ((twistedEquiv hm hσ0).conj (twistedRefl m σ hσ)) (Pi.single j 1) j
      = (if (j : ℕ) = 0 then 1 else 0) + (if 2 * (j : ℕ) = m then (σ : ℂ) else 0) := by
    intro j
    rw [LinearEquiv.conj_apply_apply, twistedEquiv_apply, twistedRefl_apply]
    set c := (twistedEquiv hm hσ0).symm (Pi.single j 1) with hcdef
    have hcv : ∀ i : Fin m, (c : ℤ → ℂ) ((i : ℕ) : ℤ) = (Pi.single j (1 : ℂ) : Fin m → ℂ) i := by
      intro i
      rw [← twistedEquiv_apply hm hσ0 c i, hcdef, LinearEquiv.apply_symm_apply]
    by_cases hj : (j : ℕ) = 0
    · have hj' : j = ⟨0, hm⟩ := Fin.ext hj
      have h2 : ¬ 2 * (j : ℕ) = m := by omega
      rw [if_pos hj, if_neg h2, add_zero, show -((j : ℕ) : ℤ) = ((j : ℕ) : ℤ) by rw [hj]; simp,
        hcv j, Pi.single_eq_same]
    · have hlt : m - (j : ℕ) < m := by omega
      have hneg : -((j : ℕ) : ℤ) = (((⟨m - j, hlt⟩ : Fin m) : ℕ) : ℤ) - m := by
        simp only
        omega
      rw [if_neg hj, zero_add, hneg, twisted_neg hσ c.2, hcv]
      by_cases h2 : 2 * (j : ℕ) = m
      · have he : (⟨m - j, hlt⟩ : Fin m) = j := Fin.ext (by simp only; omega)
        rw [if_pos h2, he, Pi.single_eq_same, mul_one]
      · have he : (⟨m - j, hlt⟩ : Fin m) ≠ j := fun h => h2 (by
          have := congrArg Fin.val h
          simp only at this
          omega)
        rw [if_neg h2, Pi.single_eq_of_ne he, mul_zero]
  rw [Finset.sum_congr rfl fun j _ => hdiag j, Finset.sum_add_distrib, sum_fin_indicator]
  rw [if_pos hm]
  unfold reflTrace
  by_cases hodd : m % 2 = 1
  · have hne : ∀ j : Fin m, ¬ 2 * (j : ℕ) = m := fun j h => by omega
    rw [Finset.sum_eq_zero (fun j _ => if_neg (hne j)), if_pos hodd]
    push_cast
    ring
  · have hsum : ∑ j : Fin m, (if 2 * (j : ℕ) = m then (σ : ℂ) else 0)
        = ∑ j : Fin m, (if (j : ℕ) = m / 2 then (σ : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : 2 * (j : ℕ) = m ↔ (j : ℕ) = m / 2 := by omega
      simp only [hiff]
    rw [hsum, sum_fin_indicator, if_pos (by omega), if_neg hodd]
    push_cast
    ring

/-- C2: the trace of the half-period reflection `y_j ↦ y_{−j−1}` is `t̃_m(σ)`. -/
theorem trace_twistedHalfRefl {m : ℕ} (hm : 0 < m) (σ : ℤ) (hσ1 : σ = 1 ∨ σ = -1) :
    LinearMap.trace ℂ (twisted m σ)
        (twistedHalfRefl m σ (by rcases hσ1 with rfl | rfl <;> norm_num))
      = (halfReflTrace m σ : ℂ) := by
  have hσ : (σ : ℂ) * σ = 1 := by rcases hσ1 with rfl | rfl <;> norm_num
  have hσ0 := sigma_ne_zero hσ
  rw [← LinearMap.trace_conj' _ (twistedEquiv hm hσ0), trace_pi_eq_sum]
  have hdiag : ∀ j : Fin m,
      ((twistedEquiv hm hσ0).conj (twistedHalfRefl m σ hσ)) (Pi.single j 1) j
        = if 2 * (j : ℕ) + 1 = m then (σ : ℂ) else 0 := by
    intro j
    rw [LinearEquiv.conj_apply_apply, twistedEquiv_apply, twistedHalfRefl_apply]
    set c := (twistedEquiv hm hσ0).symm (Pi.single j 1) with hcdef
    have hcv : ∀ i : Fin m, (c : ℤ → ℂ) ((i : ℕ) : ℤ) = (Pi.single j (1 : ℂ) : Fin m → ℂ) i := by
      intro i
      rw [← twistedEquiv_apply hm hσ0 c i, hcdef, LinearEquiv.apply_symm_apply]
    have hlt : m - 1 - (j : ℕ) < m := by omega
    have hneg : -((j : ℕ) : ℤ) - 1 = (((⟨m - 1 - j, hlt⟩ : Fin m) : ℕ) : ℤ) - m := by
      simp only
      omega
    rw [hneg, twisted_neg hσ c.2, hcv]
    by_cases h2 : 2 * (j : ℕ) + 1 = m
    · have he : (⟨m - 1 - j, hlt⟩ : Fin m) = j := Fin.ext (by simp only; omega)
      rw [if_pos h2, he, Pi.single_eq_same, mul_one]
    · have he : (⟨m - 1 - j, hlt⟩ : Fin m) ≠ j := fun h => h2 (by
        have := congrArg Fin.val h
        simp only at this
        omega)
      rw [if_neg h2, Pi.single_eq_of_ne he, mul_zero]
  rw [Finset.sum_congr rfl fun j _ => hdiag j]
  unfold halfReflTrace
  by_cases hodd : m % 2 = 1
  · have hsum : ∑ j : Fin m, (if 2 * (j : ℕ) + 1 = m then (σ : ℂ) else 0)
        = ∑ j : Fin m, (if (j : ℕ) = m / 2 then (σ : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : 2 * (j : ℕ) + 1 = m ↔ (j : ℕ) = m / 2 := by omega
      simp only [hiff]
    rw [hsum, sum_fin_indicator, if_pos (by omega), if_pos hodd]
  · have hne : ∀ j : Fin m, ¬ 2 * (j : ℕ) + 1 = m := fun j h => by omega
    rw [Finset.sum_eq_zero (fun j _ => if_neg (hne j)), if_neg hodd]
    push_cast
    rfl

/-! ### Eigenspace dimensions -/

/-- C1: the `η`-eigenspace of the reflection has dimension `(m + η t_m(σ))/2`. -/
theorem finrank_eigenspace_twistedRefl {m : ℕ} (hm : 0 < m) (σ η : ℤ) (hσ1 : σ = 1 ∨ σ = -1)
    (hη : η = 1 ∨ η = -1) :
    (finrank ℂ (LinearMap.ker (twistedRefl m σ (by rcases hσ1 with rfl | rfl <;> norm_num)
        - (η : ℂ) • LinearMap.id)) : ℤ) = eigDim m η (reflTrace m σ) := by
  have hσ : (σ : ℂ) * σ = 1 := by rcases hσ1 with rfl | rfl <;> norm_num
  have := twisted_finiteDimensional hm (sigma_ne_zero hσ)
  have h := two_mul_finrank_eigenspace (twistedRefl m σ hσ) (twistedRefl_invol m σ hσ) (η : ℂ)
    (by rcases hη with rfl | rfl <;> norm_num)
  rw [trace_twistedRefl hm σ hσ1, finrank_twisted hm (sigma_ne_zero hσ)] at h
  have h' : (2 * (finrank ℂ (LinearMap.ker (twistedRefl m σ hσ - (η : ℂ) • LinearMap.id)) : ℤ))
      = (m : ℤ) + η * reflTrace m σ := by
    exact_mod_cast h
  unfold eigDim
  omega

/-- C2: the `η`-eigenspace of the half-period reflection has dimension `(m + η t̃_m(σ))/2`. -/
theorem finrank_eigenspace_twistedHalfRefl {m : ℕ} (hm : 0 < m) (σ η : ℤ)
    (hσ1 : σ = 1 ∨ σ = -1) (hη : η = 1 ∨ η = -1) :
    (finrank ℂ (LinearMap.ker (twistedHalfRefl m σ (by rcases hσ1 with rfl | rfl <;> norm_num)
        - (η : ℂ) • LinearMap.id)) : ℤ) = eigDim m η (halfReflTrace m σ) := by
  have hσ : (σ : ℂ) * σ = 1 := by rcases hσ1 with rfl | rfl <;> norm_num
  have := twisted_finiteDimensional hm (sigma_ne_zero hσ)
  have h := two_mul_finrank_eigenspace (twistedHalfRefl m σ hσ) (twistedHalfRefl_invol m σ hσ)
    (η : ℂ) (by rcases hη with rfl | rfl <;> norm_num)
  rw [trace_twistedHalfRefl hm σ hσ1, finrank_twisted hm (sigma_ne_zero hσ)] at h
  have h' : (2 * (finrank ℂ (LinearMap.ker (twistedHalfRefl m σ hσ - (η : ℂ) • LinearMap.id)) : ℤ))
      = (m : ℤ) + η * halfReflTrace m σ := by
    exact_mod_cast h
  unfold eigDim
  omega

end Frames
