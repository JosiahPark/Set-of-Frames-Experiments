import FramesAudit.Basic

/-!
# A2 (first part). Polynomial–Gaussian windows

Roadmap item A2, first part. Definitions and elementary lemmas.

* `polyGauss c P` is the window `t ↦ P(t) e^{−ct²}` for a complex polynomial `P`.
* `polyGaussLin c` is `P ↦ polyGauss c P` as a `ℂ`-linear map.
* `V n c` is the space `{P e^{−c t²} : deg P ≤ n}` of the paper, as a `Submodule`.
* `degreeSet W` is the set of degrees of nonzero polynomials in a space `W` of polynomials. For a
  finite-dimensional `W` these are exactly the echelon degrees (where `dim (W ∩ deg≤k)` increases).
* `missingHermiteSpan r` is `span{He₀, …, He_{r−2}, He_r}` with the (probabilists') Hermite
  polynomials `Polynomial.hermite`, mapped to `ℂ`. Proved: each listed degree occurs
  (`missingProfile_mem_degreeSet`).

What this file does NOT prove: that `degreeSet` of the missing-Hermite span is exactly
`{0, …, r−2, r}` (the reverse inclusion is the second part of item A2), that the physicists'
normalized Hermite functions of the paper differ from these by a dilation and nonzero constants, or
anything about frames.
-/

namespace Frames

open Polynomial

/-- The polynomial–Gaussian window `P(t) e^{−ct²}`. -/
noncomputable def polyGauss (c : ℂ) (P : ℂ[X]) : ℝ → ℂ :=
  fun t => P.eval (t : ℂ) * Complex.exp (-c * (t : ℂ) ^ 2)

/-- `P ↦ P(t) e^{−ct²}` as a linear map. -/
noncomputable def polyGaussLin (c : ℂ) : ℂ[X] →ₗ[ℂ] (ℝ → ℂ) where
  toFun := polyGauss c
  map_add' P Q := by
    funext t
    simp [polyGauss, add_mul]
  map_smul' a P := by
    funext t
    simp [polyGauss, mul_assoc]

/-- The space `V_n(c) = {P e^{−ct²} : deg P ≤ n}`. -/
noncomputable def V (n : ℕ) (c : ℂ) : Submodule ℂ (ℝ → ℂ) :=
  (Polynomial.degreeLE ℂ (n : WithBot ℕ)).map (polyGaussLin c)

theorem polyGauss_mem_V {n : ℕ} {c : ℂ} {P : ℂ[X]} (hP : P.natDegree ≤ n) : polyGauss c P ∈ V n c :=
  Submodule.mem_map_of_mem (p := Polynomial.degreeLE ℂ (n : WithBot ℕ)) (f := polyGaussLin c)
    (Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hP))

/-- The degrees of the nonzero members of a space of polynomials. -/
def degreeSet (W : Submodule ℂ ℂ[X]) : Set ℕ := {k | ∃ P ∈ W, P ≠ 0 ∧ P.natDegree = k}

/-- The Hermite polynomial `He_n` over `ℂ`. -/
noncomputable def hermiteC (n : ℕ) : ℂ[X] := (hermite n).map (Int.castRingHom ℂ)

theorem natDegree_hermiteC (n : ℕ) : (hermiteC n).natDegree = n := by
  unfold hermiteC
  rw [(hermite_monic n).natDegree_map, natDegree_hermite]

theorem hermiteC_ne_zero (n : ℕ) : hermiteC n ≠ 0 :=
  ((hermite_monic n).map (Int.castRingHom ℂ)).ne_zero

/-- `span{He₀, …, He_{r−2}, He_r}`, indexed by the profile `missingProfile r`. -/
noncomputable def missingHermiteSpan (r : ℕ) : Submodule ℂ ℂ[X] :=
  Submodule.span ℂ (Set.range fun s : Fin r => hermiteC (missingProfile r s))

theorem missingProfile_mem_degreeSet (r : ℕ) (s : Fin r) :
    missingProfile r s ∈ degreeSet (missingHermiteSpan r) :=
  ⟨hermiteC (missingProfile r s), Submodule.subset_span ⟨s, rfl⟩, hermiteC_ne_zero _,
    natDegree_hermiteC _⟩

end Frames
