import Mathlib

/-!
# D1–D2. Two cases of the rectangular matrix-space obstruction (Lemma 5.1)

Lemma 5.1 of the paper: every `(k+1)`-dimensional linear family of `(m+k−1) × m` complex matrices
has a rank-deficient member at a nonzero parameter. The paper proves it with Chern classes.

Proved here:

* `column_family_degenerate` (D1, the case `m = 1`): a linear family `x ↦ ∑ xᵢ vᵢ` of `k × 1`
  matrices (`vᵢ ∈ ℂᵏ`) with `k + 1` parameters vanishes at some nonzero parameter, because
  `k + 1` vectors in `ℂᵏ` are linearly dependent.
* `square_pencil_singular` (D2, the case `k = 1`): for `m × m` complex matrices `A, B` with
  `m ≥ 1`, some `(s, t) ≠ (0, 0)` has `det (s A + t B) = 0`. If `B` is singular take `(0, 1)`;
  otherwise an eigenvalue `μ` of `B⁻¹A` (which exists as `ℂ` is algebraically closed) gives
  `(1, −μ)`. This is the square-pencil case behind the paper's "finite construction in degrees two
  and three".

What this file does NOT prove: the general case of Lemma 5.1 (roadmap D3), or anything about the
Bloch matrices of §5 to which the lemma is applied.
-/

namespace Frames

open Matrix

/-- D1: `k + 1` vectors in `ℂᵏ` admit a nontrivial vanishing linear combination. -/
theorem column_family_degenerate (k : ℕ) (v : Fin (k + 1) → (Fin k → ℂ)) :
    ∃ x : Fin (k + 1) → ℂ, x ≠ 0 ∧ ∑ i, x i • v i = 0 := by
  have hnot : ¬ LinearIndependent ℂ v := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fin_fun] at this
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  exact ⟨g, fun h => hi (by simp [h]), hg⟩

/-- D2: every pencil of square complex matrices of size `m ≥ 1` has a singular member at a
nonzero parameter. -/
theorem square_pencil_singular {m : ℕ} (hm : 1 ≤ m) (A B : Matrix (Fin m) (Fin m) ℂ) :
    ∃ s t : ℂ, (s, t) ≠ (0, 0) ∧ (s • A + t • B).det = 0 := by
  by_cases hB : B.det = 0
  · exact ⟨0, 1, by simp, by simpa using hB⟩
  · haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' (B⁻¹ * A))
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv0 : v ≠ 0 := (Module.End.hasEigenvector_iff.mp hv).2
    have h1 : (B⁻¹ * A) *ᵥ v = μ • v := by
      have := hv.apply_eq_smul
      rwa [Matrix.toLin'_apply] at this
    have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
    have h2 : A *ᵥ v = μ • (B *ᵥ v) := by
      have := congrArg (fun w => B *ᵥ w) h1
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBu,
        Matrix.one_mul, Matrix.mulVec_smul] at this
      exact this
    refine ⟨1, -μ, by simp, ?_⟩
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, hv0, ?_⟩
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, one_smul, h2, neg_smul,
      add_neg_cancel]

end Frames
