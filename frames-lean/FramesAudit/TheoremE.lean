import FramesAudit.TheoremD
import FramesAudit.TheoremANecessity
import FramesAudit.TheoremEFailure
import FramesAudit.AreaArithmetic

/-!
# F4. Theorem E, the frame set of the missing-Hermite family (conditional)

Roadmap item F4. Theorem E of the paper: for the space `𝒰_r = span{h₀, …, h_{r−2}, h_r}` with a
common Gaussian, a system of windows spanning it is a frame over a lattice of area `δ` if and only
if `δ < r` and `δ ≠ r − 1/q` for every `q ≥ 1`. Here `r = k + 1`, and the windows are
`Qᵢ e^{−ct²}` with `span{Qᵢ} = span{He_{d_s}(κt)}`, `d = 0, …, r−2, r`, `κ ≠ 0`, `ℜc > 0`.

Proved here:

* `strictMono_missingProfile`: the profile `0, …, r−2, r` is strictly increasing.
* `theoremE`: the equivalence, on every lattice.

Sufficiency is Theorem D (F1) with the arithmetic of B2; failure at `δ = r − 1/q` and `δ = r` is
F4a, moved to every lattice by metaplectic covariance (which keeps degrees and parities); `δ > r`
is excluded by the density theorem.

Conditional on `BoundedKernelCriterion` (Lemma 2.1), `MetaplecticCovariance` (§2) and
`DensityNecessity`, none of which is proved.

What this file does NOT prove: any of the named inputs, or that the paper's normalized Hermite
functions `h_n` are multiples of `He_n(κt) e^{−ct²}` for `κ = 2√π`, `c = π`.
-/

namespace Frames

open Polynomial

theorem strictMono_missingProfile (r : ℕ) : StrictMono (missingProfile r) := by
  intro s t h
  have h' : (s : ℕ) < t := h
  have := t.isLt
  unfold missingProfile
  split_ifs <;> omega

/-- **Theorem E** (conditional on Lemma 2.1, metaplectic covariance and the density theorem). -/
theorem theoremE (hBK : BoundedKernelCriterion) (hMC : MetaplecticCovariance)
    (hDN : DensityNecessity) {k : ℕ} {c : ℂ} (hc : 0 < c.re) {κ : ℂ} (hκ : κ ≠ 0) {ι : Type}
    [Fintype ι] (Qs : ι → ℂ[X])
    (hspan : Submodule.span ℂ (Set.range Qs) = Submodule.span ℂ
      (Set.range fun s : Fin (k + 1) => (hermiteC (missingProfile (k + 1) s)).comp (C κ * X)))
    (Λ : Lattice) :
    IsFrame (fun i => polyGauss c (Qs i)) Λ ↔
      Λ.area < (k + 1 : ℕ) ∧ ∀ q : ℕ, 0 < q → Λ.area ≠ (k + 1 : ℕ) - 1 / (q : ℝ) := by
  set H : Fin (k + 1) → ℂ[X] :=
    fun s => (hermiteC (missingProfile (k + 1) s)).comp (C κ * X) with hH
  have hH0 : ∀ s, H s ≠ 0 := fun s => hermiteDil_ne_zero _ hκ
  have hHd : ∀ s, (H s).natDegree = missingProfile (k + 1) s := fun s => by
    simp only [hH]
    rw [natDegree_comp, natDegree_C_mul_X _ hκ, mul_one, natDegree_hermiteC]
  have hHQ : ∀ s, H s ∈ Submodule.span ℂ (Set.range Qs) := fun s => by
    rw [hspan]
    exact Submodule.subset_span ⟨s, rfl⟩
  have hQH : ∀ i, Qs i ∈ Submodule.span ℂ (Set.range H) := fun i => by
    rw [← hspan]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hQ : ∃ i, Qs i ≠ 0 := by
    by_contra h
    push Not at h
    have : H 0 ∈ (⊥ : Submodule ℂ ℂ[X]) := by
      refine Submodule.span_le.mpr ?_ (hHQ 0)
      rintro _ ⟨i, rfl⟩
      simp [h i]
    exact hH0 0 (by simpa using this)
  constructor
  · intro hfr
    obtain ⟨α, β, hα, hβ, c', T, he, hc', hT, hiff⟩ := hMC Λ c hc
    have hfrT := (hiff ι Qs).mp hfr
    have hpar : ∀ s, (T (H s)).comp (-X) = (-1 : ℂ) ^ missingProfile (k + 1) s • T (H s) := by
      intro s
      have h := hermiteDil_parity (missingProfile (k + 1) s) κ
      rcases neg_one_pow_eq_or ℂ (missingProfile (k + 1) s) with e | e
      · rw [e, one_smul] at h ⊢
        exact hT.2.1 _ h
      · rw [e, neg_one_smul] at h ⊢
        exact hT.2.2 _ h
    have hTspan : ∀ i, T (Qs i) ∈ Submodule.span ℂ (Set.range fun s => T (H s)) := by
      intro i
      have e : (Set.range fun s => T (H s)) = (T : ℂ[X] →ₗ[ℂ] ℂ[X]) '' Set.range H := by
        rw [← Set.range_comp]
        rfl
      rw [e, Submodule.span_image]
      exact Submodule.mem_map_of_mem (hQH i)
    have hTQ : ∃ i, T (Qs i) ≠ 0 := by
      obtain ⟨i, hi⟩ := hQ
      exact ⟨i, (LinearEquiv.map_ne_zero_iff T).mpr hi⟩
    have hTH : ∃ s, T (H s) ≠ 0 := ⟨0, (LinearEquiv.map_ne_zero_iff T).mpr (hH0 0)⟩
    -- the frame for the Hermite family itself, for the density theorem
    have hfrH : IsFrame (fun s => polyGauss c (H s)) Λ := by
      refine (hiff (Fin (k + 1)) H).mpr
        ((hBK _ c' hc' _ hTH α β hα hβ).mpr fun x a hk => ?_)
      exact (hBK ι c' hc' _ hTQ α β hα hβ).mp hfrT x a
        (isBoundedKernel_of_span hc' hβ.ne' hk hTspan)
    have hle : Λ.area ≤ (k + 1 : ℕ) := by
      simpa using hDN.1 (Fin (k + 1)) c hc H Λ hfrH
    have hcrit : Λ.area ≠ (k + 1 : ℕ) := fun h =>
      theoremE_fails_critical hBK hc' (fun s => T (H s)) hpar (fun i => T (Qs i)) hTspan hTQ hα hβ
        (he.trans h) hfrT
    refine ⟨lt_of_le_of_ne hle hcrit, fun q hq h => ?_⟩
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hprod : Λ.area * q = ((k + 1 : ℕ) : ℝ) * q - 1 := by
      rw [h]; field_simp
    have h1 : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) * q := by
      have := mul_pos Λ.area_pos (show (0 : ℝ) < q by exact_mod_cast hq)
      linarith
    have h1' : 1 < (k + 1) * q := by exact_mod_cast h1
    set p : ℕ := (k + 1) * q - 1 with hp
    have hp1 : p + 1 = (k + 1) * q := by omega
    have hpR : (p : ℝ) = Λ.area * q := by
      have : (p : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) * q := by exact_mod_cast hp1
      linarith
    refine theoremE_fails_penultimate hBK hc' (fun s => T (H s)) hpar (fun i => T (Qs i)) hTspan
      hTQ hα hβ (p := p) (q := q) (by omega) hp1 ?_ hfrT
    rw [he, hpR]
    field_simp
  · rintro ⟨hlt, hne⟩
    refine theoremD hBK hMC hc Qs hQ Λ (strictMono_missingProfile (k + 1))
      (fun s => ⟨H s, hHQ s, hH0 s, hHd s⟩) ?_
    by_cases hirr : Irrational Λ.area
    · exact Or.inl ⟨hirr, hlt⟩
    obtain ⟨p, q, hcop, he⟩ := exists_coprime_of_not_irrational Λ.area_pos hirr
    have hq : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · have := Λ.area_pos
        rw [he, h] at this
        simp at this
      · exact h
    refine Or.inr ⟨p, q, hcop, hq, he, (lt_jetMult_missing_iff k p q hq).mpr ⟨?_, ?_⟩⟩
    · have : (p : ℝ) / q < ((k + 1 : ℕ) : ℝ) := he ▸ hlt
      rw [← Rat.cast_lt (K := ℝ)]
      push_cast at this ⊢
      exact this
    · intro h
      apply hne q hq
      have := congrArg (fun x : ℚ => (x : ℝ)) h
      push_cast at this ⊢
      rw [he]
      exact this

end Frames
