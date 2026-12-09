import Mathlib

/-!
# A1. Gabor systems and frames

Roadmap item A1. Definitions and unfolding lemmas only.

* `tfShift x ω g` is the time–frequency shift `t ↦ e^{2πiωt} g(t − x)`.
* `l2Inner f g = ∫ f · conj g` and `l2NormSq f = ∫ |f|²` (Lebesgue measure on `ℝ`).
* `Lattice` is a full-rank lattice `AZ²` in the time–frequency plane, given by an invertible real
  `2 × 2` matrix `A`; `Lattice.area` is `|det A|` and `Lattice.point Λ k = A k` for `k ∈ ℤ²`.
  `Lattice.rect α β` is the rectangular lattice `αℤ × βℤ`.
* `IsFrame G Λ` says that the multiwindow Gabor system `{π(λ) gᵢ : λ ∈ Λ, i ∈ ι}` is a frame for
  `L²(ℝ)`: there are `0 < a, b` with `a‖f‖² ≤ ∑_{λ,i} |⟨f, π(λ)gᵢ⟩|² ≤ b‖f‖²` for every `f ∈ L²`
  (`MeasureTheory.MemLp f 2`), the sum being summable. Several windows are summed over the window
  index too, as in the paper (a frame for scalar `L²`, not a superframe).

What this file does NOT contain: any theorem about frames. The analytic inputs of the paper are the
named hypotheses of `Inputs.lean` (item A3).
-/

namespace Frames

open MeasureTheory

/-- The time–frequency shift `π(x, ω) g = e^{2πiω·} g(· − x)`. -/
noncomputable def tfShift (x ω : ℝ) (g : ℝ → ℂ) : ℝ → ℂ :=
  fun t => Complex.exp (2 * Real.pi * Complex.I * ω * t) * g (t - x)

/-- `⟨f, g⟩ = ∫ f · conj g`. -/
noncomputable def l2Inner (f g : ℝ → ℂ) : ℂ := ∫ t, f t * (starRingEnd ℂ) (g t)

/-- `‖f‖² = ∫ |f|²`. -/
noncomputable def l2NormSq (f : ℝ → ℂ) : ℝ := ∫ t, ‖f t‖ ^ 2

/-- A full-rank lattice `A ℤ²` in the time–frequency plane. -/
structure Lattice where
  A : Matrix (Fin 2) (Fin 2) ℝ
  det_ne_zero : A.det ≠ 0

namespace Lattice

/-- The area `|det A|` of a fundamental cell. -/
noncomputable def area (Λ : Lattice) : ℝ := |Λ.A.det|

/-- The lattice point `A k`, for `k ∈ ℤ²`. -/
noncomputable def point (Λ : Lattice) (k : Fin 2 → ℤ) : Fin 2 → ℝ :=
  Λ.A.mulVec (fun i => (k i : ℝ))

theorem area_pos (Λ : Lattice) : 0 < Λ.area := abs_pos.mpr Λ.det_ne_zero

/-- The rectangular lattice `αℤ × βℤ`. -/
noncomputable def rect (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) : Lattice :=
  ⟨Matrix.diagonal ![α, β], by simp [Matrix.det_diagonal, Fin.prod_univ_two, hα, hβ]⟩

theorem rect_area (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) : (rect α β hα hβ).area = |α * β| := by
  simp [area, rect, Matrix.det_diagonal, Fin.prod_univ_two]

end Lattice

/-- `|⟨f, π(λ) gᵢ⟩|²` for the index `(k, i)`, where `λ = A k`. -/
noncomputable def gaborCoeffSq {ι : Type*} (G : ι → ℝ → ℂ) (Λ : Lattice) (f : ℝ → ℂ)
    (p : (Fin 2 → ℤ) × ι) : ℝ :=
  ‖l2Inner f (tfShift (Λ.point p.1 0) (Λ.point p.1 1) (G p.2))‖ ^ 2

/-- The multiwindow Gabor system `{π(λ) gᵢ}` over `Λ` is a frame for `L²(ℝ)`. -/
def IsFrame {ι : Type*} (G : ι → ℝ → ℂ) (Λ : Lattice) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ f : ℝ → ℂ, MemLp f 2 →
    Summable (gaborCoeffSq G Λ f) ∧ a * l2NormSq f ≤ ∑' p, gaborCoeffSq G Λ f p ∧
      ∑' p, gaborCoeffSq G Λ f p ≤ b * l2NormSq f

theorem isFrame_iff {ι : Type*} (G : ι → ℝ → ℂ) (Λ : Lattice) :
    IsFrame G Λ ↔ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ f : ℝ → ℂ, MemLp f 2 →
      Summable (gaborCoeffSq G Λ f) ∧ a * l2NormSq f ≤ ∑' p, gaborCoeffSq G Λ f p ∧
        ∑' p, gaborCoeffSq G Λ f p ≤ b * l2NormSq f := Iff.rfl

theorem tfShift_apply (x ω : ℝ) (g : ℝ → ℂ) (t : ℝ) :
    tfShift x ω g t = Complex.exp (2 * Real.pi * Complex.I * ω * t) * g (t - x) := rfl

end Frames
