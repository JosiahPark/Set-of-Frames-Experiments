import Mathlib

/-!
# E1b. Derivatives of the Gaussian `e^{−βz²}`

Roadmap item E1b. §3 of the paper uses that `D^j φ_β = P_j · φ_β` for `φ_β(z) = e^{−βz²}`, with
`P_j` a polynomial of degree exactly `j` and leading coefficient `(−2β)^j`. This is what makes the
correspondence between polynomial factors and differential operators invertible and
degree-preserving.

Proved here:

* `gaussDerivPoly β j` is the polynomial `P_j`, defined by `P_0 = 1`, `P_{j+1} = P_j' − 2βX P_j`.
* `gaussDerivPoly_natDegree_leadingCoeff`: for `β ≠ 0`, `deg P_j = j` and the leading coefficient
  of `P_j` is `(−2β)^j`.
* `iteratedDeriv_gauss`: `D^j e^{−βz²} = P_j(z) e^{−βz²}` on `ℂ`.

What this file does NOT prove: the Gaussian series and its growth (E2), or anything about frames.
-/

namespace Frames

open Polynomial

/-- `P_0 = 1`, `P_{j+1} = P_j' − 2βX P_j`, so that `D^j e^{−βz²} = P_j(z) e^{−βz²}`. -/
noncomputable def gaussDerivPoly (β : ℂ) : ℕ → ℂ[X]
  | 0 => 1
  | j + 1 => derivative (gaussDerivPoly β j) + C (-2 * β) * X * gaussDerivPoly β j

theorem gaussDerivPoly_natDegree_leadingCoeff (β : ℂ) (hβ : β ≠ 0) (j : ℕ) :
    (gaussDerivPoly β j).natDegree = j ∧ (gaussDerivPoly β j).leadingCoeff = (-2 * β) ^ j := by
  induction j with
  | zero => simp [gaussDerivPoly]
  | succ j ih =>
    obtain ⟨hd, hl⟩ := ih
    have hc : (-2 * β) ≠ 0 := mul_ne_zero (by norm_num) hβ
    have hP0 : gaussDerivPoly β j ≠ 0 := by
      intro h
      rw [h, leadingCoeff_zero] at hl
      exact pow_ne_zero j hc hl.symm
    have hCX : C (-2 * β) * X ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) X_ne_zero
    have hq : (C (-2 * β) * X * gaussDerivPoly β j).natDegree = j + 1 := by
      rw [natDegree_mul hCX hP0, natDegree_C_mul_X _ hc, hd, add_comm]
    have hlt : (derivative (gaussDerivPoly β j)).degree
        < (C (-2 * β) * X * gaussDerivPoly β j).degree :=
      (degree_derivative_lt hP0).trans (degree_lt_degree (by rw [hq, hd]; omega))
    simp only [gaussDerivPoly]
    refine ⟨?_, ?_⟩
    · rw [natDegree_add_eq_right_of_degree_lt hlt, hq]
    · rw [leadingCoeff_add_of_degree_lt hlt, leadingCoeff_mul, leadingCoeff_C_mul_X, hl, pow_succ]
      ring

theorem iteratedDeriv_gauss (β : ℂ) (j : ℕ) :
    iteratedDeriv j (fun z : ℂ => Complex.exp (-β * z ^ 2))
      = fun z => (gaussDerivPoly β j).eval z * Complex.exp (-β * z ^ 2) := by
  induction j with
  | zero =>
    funext z
    simp [gaussDerivPoly]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    have h1 := (gaussDerivPoly β j).hasDerivAt z
    have h2 : HasDerivAt (fun z : ℂ => -β * z ^ 2) (-β * ((2 : ℕ) * z ^ (2 - 1))) z :=
      (hasDerivAt_pow 2 z).const_mul (-β)
    have h4 : HasDerivAt (fun y => (gaussDerivPoly β j).eval y * Complex.exp (-β * y ^ 2))
        ((derivative (gaussDerivPoly β j)).eval z * Complex.exp (-β * z ^ 2)
          + (gaussDerivPoly β j).eval z
            * (Complex.exp (-β * z ^ 2) * (-β * ((2 : ℕ) * z ^ (2 - 1))))) z :=
      h1.mul h2.cexp
    rw [h4.deriv]
    simp only [gaussDerivPoly, eval_add, eval_mul, eval_C, eval_X]
    norm_num
    ring

end Frames
