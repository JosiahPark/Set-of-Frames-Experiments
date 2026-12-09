import FramesAudit.Basic

/-!
# A2. Polynomial–Gaussian windows and the missing-Hermite degree profile

Roadmap item A2. Definitions and elementary lemmas.

* `polyGauss c P` is the window `t ↦ P(t) e^{−ct²}` for a complex polynomial `P`.
* `polyGaussLin c` is `P ↦ polyGauss c P` as a `ℂ`-linear map.
* `V n c` is the space `{P e^{−c t²} : deg P ≤ n}` of the paper, as a `Submodule`.
* `degreeSet W` is the set of degrees of nonzero polynomials in a space `W` of polynomials. For a
  finite-dimensional `W` these are exactly the echelon degrees (where `dim (W ∩ deg≤k)` increases).
* `missingHermiteSpan r` is `span{He₀, …, He_{r−2}, He_r}` with the (probabilists') Hermite
  polynomials `Polynomial.hermite`, mapped to `ℂ`. Proved: `degreeSet_missingHermiteSpan`, its
  degree set is exactly `{0, …, r−2, r}` (the range of `missingProfile r`), which is the statement
  "the degree profile of `𝒰_r` is `0, 1, …, r − 2, r`" of §6.

What this file does NOT prove: that `degreeSet` agrees with the paper's definition through the
dimension jumps of `W ∩ deg≤k` (this file uses the degree set as the definition), that the
physicists' normalized Hermite functions of the paper differ from these by a dilation and nonzero
constants (which does not change degrees), or anything about frames.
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

theorem missingProfile_injective (r : ℕ) : Function.Injective (missingProfile r) := by
  intro s t h
  simp only [missingProfile_apply] at h
  have hs := s.isLt
  have ht := t.isLt
  apply Fin.ext
  split_ifs at h <;> omega

/-- The degree profile of `span{He₀, …, He_{r−2}, He_r}` is `0, …, r−2, r`. -/
theorem degreeSet_missingHermiteSpan (r : ℕ) :
    degreeSet (missingHermiteSpan r) = Set.range (missingProfile r) := by
  apply Set.Subset.antisymm
  · rintro k ⟨P, hP, hP0, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hP
    have hdeg : ∀ s, c s ≠ 0 →
        (c s • hermiteC (missingProfile r s)).degree = ((missingProfile r s : ℕ) : WithBot ℕ) := by
      intro s hs
      rw [Polynomial.smul_eq_C_mul, degree_C_mul hs, degree_eq_natDegree (hermiteC_ne_zero _),
        natDegree_hermiteC]
    have hpair : Set.Pairwise
        {i | i ∈ (Finset.univ : Finset (Fin r)) ∧ c i • hermiteC (missingProfile r i) ≠ 0}
        (Function.onFun Ne (degree ∘ fun s => c s • hermiteC (missingProfile r s))) := by
      intro i hi j hj hij
      have hci : c i ≠ 0 := fun h => hi.2 (by rw [h, zero_smul])
      have hcj : c j ≠ 0 := fun h => hj.2 (by rw [h, zero_smul])
      simp only [Function.onFun, Function.comp_apply]
      rw [hdeg i hci, hdeg j hcj]
      intro h
      exact hij (missingProfile_injective r (by exact_mod_cast h))
    have hsum := degree_sum_eq_of_disjoint (fun s => c s • hermiteC (missingProfile r s))
      Finset.univ hpair
    have hne : (Finset.univ : Finset (Fin r)).Nonempty := by
      rcases (Finset.univ : Finset (Fin r)).eq_empty_or_nonempty with h | h
      · exfalso
        apply hP0
        rw [h, Finset.sum_empty]
      · exact h
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne
      (fun s => degree (c s • hermiteC (missingProfile r s)))
    have hci : c i ≠ 0 := by
      intro h
      apply hP0
      rw [← degree_eq_bot, hsum, hi]
      simp [h]
    exact ⟨i, (natDegree_eq_of_degree_eq_some (by rw [hsum, hi, hdeg i hci])).symm⟩
  · rintro _ ⟨s, rfl⟩
    exact missingProfile_mem_degreeSet r s

end Frames
