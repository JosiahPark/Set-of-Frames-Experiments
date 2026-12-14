import Mathlib

/-!
# E3a. Wronskians of analytic functions

Roadmap item E3a. Mathlib has the Wronskian of two polynomials only. §3 of the paper uses the
Wronskian `Wr(F₀, …, F_{N−1})` of `N` entire functions: the determinant of the `N × N` matrix whose
`(i, j)` entry is the `i`-th derivative of `F_j`. Rows are derivative orders and columns are
functions, as in the proof of Lemma 3.1 (row `v_k` = the `k`-th derivatives).

Proved here:

* `wronskian f z`: the definition, with unfolding lemma `wronskian_def`.
* `wronskian_comp_add_const`: `Wr(f₀(· + a), …)(z) = Wr(f₀, …)(z + a)` (translation).
* `wronskian_const_mul`: `Wr(v₀ f₀, …, v_{N−1} f_{N−1}) = (∏ v_j) Wr(f₀, …, f_{N−1})` for constants `v_j`.
* `wronskian_mul_left`: the common-factor rule `Wr(g f₀, …, g f_{N−1}) = g^N Wr(f₀, …, f_{N−1})` for
  entire `g` and `f_j`. By the Leibniz rule the matrix of `g f_j` is `L · B` with `B` the matrix of
  the `f_j` and `L` lower triangular with diagonal `g`.

What this file does NOT prove: the quasi-periodicity and growth of `W_N = Wr(F(· − jα))` (E3b), the
vanishing order of a Wronskian (E4), or that a Wronskian of independent functions is `≢ 0` (E5).
-/

namespace Frames

open Matrix Finset

/-- The Wronskian of `N` functions `ℂ → ℂ`: `det [D^i f_j (z)]`, rows `i` = derivative orders. -/
noncomputable def wronskian {N : ℕ} (f : Fin N → ℂ → ℂ) (z : ℂ) : ℂ :=
  (Matrix.of fun i j : Fin N => iteratedDeriv i (f j) z).det

theorem wronskian_def {N : ℕ} (f : Fin N → ℂ → ℂ) (z : ℂ) :
    wronskian f z = (Matrix.of fun i j : Fin N => iteratedDeriv i (f j) z).det := rfl

theorem wronskian_comp_add_const {N : ℕ} (f : Fin N → ℂ → ℂ) (a z : ℂ) :
    wronskian (fun j w => f j (w + a)) z = wronskian f (z + a) := by
  simp only [wronskian_def, iteratedDeriv_comp_add_const]

theorem wronskian_const_mul {N : ℕ} (v : Fin N → ℂ) (f : Fin N → ℂ → ℂ) (z : ℂ) :
    wronskian (fun j w => v j * f j w) z = (∏ j, v j) * wronskian f z := by
  simp only [wronskian_def]
  rw [← Matrix.det_mul_row]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  exact iteratedDeriv_const_mul_field (v j) (f j) |>.symm ▸ rfl

/-- Reindexing the Leibniz sum: `∑_{k ≤ i} a_k = ∑_{l < N} [l ≤ i] a_{i−l}` for `i < N`. -/
theorem sum_range_eq_sum_fin_ite {N i : ℕ} (hi : i < N) (a : ℕ → ℂ) :
    ∑ k ∈ range (i + 1), a k = ∑ l : Fin N, if (l : ℕ) ≤ i then a (i - l) else 0 := by
  rw [← Finset.sum_range_reflect, Fin.sum_univ_eq_sum_range (fun l => if l ≤ i then a (i - l) else 0),
    ← Finset.sum_filter]
  have hfilt : (range N).filter (· ≤ i) = range (i + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt]
  refine Finset.sum_congr rfl fun l hl => ?_
  congr 1

/-- The common-factor rule `Wr(g f₀, …, g f_{N−1}) = g^N Wr(f₀, …, f_{N−1})`. -/
theorem wronskian_mul_left {N : ℕ} {g : ℂ → ℂ} {f : Fin N → ℂ → ℂ} (hg : Differentiable ℂ g)
    (hf : ∀ j, Differentiable ℂ (f j)) (z : ℂ) :
    wronskian (fun j w => g w * f j w) z = g z ^ N * wronskian f z := by
  set L : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i l =>
    if (l : ℕ) ≤ i then ((i : ℕ).choose (i - l) : ℂ) * iteratedDeriv (i - l) g z else 0
  set B : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun l j => iteratedDeriv l (f j) z
  have hA : (Matrix.of fun i j : Fin N => iteratedDeriv i (fun w => g w * f j w) z) = L * B := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply, iteratedDeriv_fun_mul (hg.contDiff.contDiffAt)
      ((hf j).contDiff.contDiffAt), sum_range_eq_sum_fin_ite i.isLt]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [L, B, Matrix.of_apply]
    split_ifs with h
    · rw [Nat.sub_sub_self h]
    · ring
  have hL : L.IsLowerTriangular := by
    intro i l hil
    simp only [L, Matrix.of_apply]
    exact ite_eq_right (not_le.mpr hil)
  have hdiag : ∀ i, L i i = g z := by
    intro i
    simp [L]
  rw [wronskian_def, hA, Matrix.det_mul, Matrix.det_of_isLowerTriangular L hL]
  simp only [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

end Frames
