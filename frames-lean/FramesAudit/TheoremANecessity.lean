import FramesAudit.PencilObstructionGeneral

/-!
# F5. Theorem A, necessity (conditional on the named inputs)

Roadmap item F5. Theorem A of the paper: for `ℜc > 0`, `n ≥ 0` and a lattice `Λ` of area `δ`, every
nonzero `g ∈ V_n(c)` generates a frame over `Λ` if and only if `0 < δ < 1` and either `δ ∉ ℚ` or
`δ = p/q` in lowest terms with `q − p > n`. This file proves the "only if" direction. The paper
derives it from Theorem B (Chern classes); here, as the roadmap plans, it comes from Theorem C
(`theoremC'`, where Lemma 5.1 is proved) and the classical density results:

* at `δ ≥ 1`, the window `e^{−ct²}` (degree `0 ≤ n`) is not a frame: `DensityNecessity` gives
  `δ ≤ 1` for one window and excludes `δ = 1` (Balian–Low);
* at reduced `δ = p/q < 1` with `q − p ≤ n`, `theoremC'` gives a nonzero `P` of degree
  `≤ q − p ≤ n` whose window is not a frame.

Proved here:

* `polyGauss_ne_zero`: `P e^{−ct²}` is not the zero function when `P ≠ 0`, so the paper's
  "nonzero `g ∈ V_n(c)`" are exactly the windows of nonzero `P` of degree `≤ n`.
* `area_lt_one_of_frame`: a single polynomial–Gaussian frame window forces `δ < 1`.
* `exists_coprime_of_not_irrational`: a positive rational has a reduced form `p/q` in `ℕ`.
* `theoremA_necessity`: if every nonzero `P` of degree `≤ n` gives a frame over `Λ`, then
  `δ < 1` and `n < q − p` for every reduced `δ = p/q`.
* `theoremA_necessity_V`: the same with the hypothesis in the paper's form, for every nonzero
  `g ∈ V n c`.
* `theoremA_necessity_paper`: the conclusion in the paper's form
  `0 < δ < 1 ∧ (δ ∉ ℚ ∨ ∃ reduced p/q = δ with q − p > n)`.
* `theoremA_exists_nonframe`: the contrapositive, an explicit nonzero `P` of degree `≤ n` that
  is not a frame window when `δ ≥ 1` or when `δ = p/q` is reduced with `q − p ≤ n`.

Every result is conditional on the named inputs `BoundedKernelCriterion` (Lemma 2.1),
`MetaplecticCovariance` (§2) and `DensityNecessity` (density theorem and Balian–Low), which are
not proved (roadmap A3).

What this file does NOT prove: the "if" direction of Theorem A (sufficiency, roadmap F2, which
needs F1 and Lemma 3.2), Theorem B, or any of the three named inputs. Nothing here uses Chern
classes; it recovers only the part of Theorem B that Theorem A needs.
-/

namespace Frames

open Polynomial

/-- `P(t) e^{−ct²}` is not the zero function on `ℝ` when `P ≠ 0`. -/
theorem polyGauss_ne_zero {c : ℂ} {P : ℂ[X]} (hP : P ≠ 0) : polyGauss c P ≠ 0 := by
  intro h
  apply hP
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective Complex.ofReal_injective)
  rintro _ ⟨t, rfl⟩
  have h1 : polyGauss c P t = 0 := congrFun h t
  simp only [polyGauss] at h1
  have h2 : P.eval (t : ℂ) = 0 := (mul_eq_zero.mp h1).resolve_right (Complex.exp_ne_zero _)
  exact h2

/-- One polynomial–Gaussian frame window forces area `< 1` (density and Balian–Low). -/
theorem area_lt_one_of_frame (hDN : DensityNecessity) {c : ℂ} (hc : 0 < c.re) {P : ℂ[X]}
    {Λ : Lattice} (hfr : IsFrame (fun _ : Unit => polyGauss c P) Λ) : Λ.area < 1 := by
  have h1 : Λ.area ≤ (Fintype.card Unit : ℝ) := hDN.1 Unit c hc (fun _ => P) Λ hfr
  have h2 : Λ.area ≠ 1 := hDN.2 c hc P Λ hfr
  rw [Fintype.card_unit, Nat.cast_one] at h1
  exact lt_of_le_of_ne h1 h2

/-- A positive real that is not irrational is `p/q` with `p, q ∈ ℕ` coprime. -/
theorem exists_coprime_of_not_irrational {x : ℝ} (hx : 0 < x) (h : ¬ Irrational x) :
    ∃ p q : ℕ, Nat.Coprime p q ∧ x = (p : ℝ) / q := by
  unfold Irrational at h
  push Not at h
  obtain ⟨r, rfl⟩ := h
  have hr : (0 : ℚ) < r := by exact_mod_cast hx
  have hnum : ((r.num.natAbs : ℕ) : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr.le)
  refine ⟨r.num.natAbs, r.den, r.reduced, ?_⟩
  rw [Rat.cast_def]
  congr 1
  have h4 : (((r.num.natAbs : ℕ) : ℤ) : ℝ) = ((r.num : ℤ) : ℝ) := by rw [hnum]
  have h3 : ((r.num.natAbs : ℕ) : ℝ) = ((r.num : ℤ) : ℝ) := by
    rw [← h4, Int.cast_natCast]
  exact h3.symm

/-- **Theorem A, necessity** (conditional on Lemma 2.1, metaplectic covariance and the density
theorem): if every nonzero polynomial of degree `≤ n` gives a frame window over `Λ`, then the area
is `< 1` and every reduced form `p/q` of it has `q − p > n`. -/
theorem theoremA_necessity (hBK : BoundedKernelCriterion) (hMC : MetaplecticCovariance)
    (hDN : DensityNecessity) {c : ℂ} (hc : 0 < c.re) (n : ℕ) (Λ : Lattice)
    (hall : ∀ P : ℂ[X], P ≠ 0 → P.natDegree ≤ n →
      IsFrame (fun _ : Unit => polyGauss c P) Λ) :
    Λ.area < 1 ∧ ∀ p q : ℕ, Nat.Coprime p q → Λ.area = (p : ℝ) / q → n < q - p := by
  have h1 : Λ.area < 1 :=
    area_lt_one_of_frame hDN hc (hall 1 one_ne_zero (by rw [natDegree_one]; exact Nat.zero_le n))
  refine ⟨h1, fun p q hcop harea => ?_⟩
  have hpos := Λ.area_pos
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, Nat.cast_zero, div_zero] at harea
      linarith
    · exact h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · rw [h, Nat.cast_zero, zero_div] at harea
      linarith
    · exact h
  have hpq : p < q := by
    have h2 : (p : ℝ) / q < 1 := by
      rw [← harea]
      exact h1
    rw [div_lt_one hq'] at h2
    exact_mod_cast h2
  by_contra hn
  push Not at hn
  obtain ⟨P, hP0, hdeg, -, hnf⟩ := theoremC' hBK hMC hc hp hpq hcop Λ harea
  exact hnf (hall P hP0 (hdeg.trans hn))

/-- Theorem A, necessity, with the hypothesis in the paper's form: every nonzero `g ∈ V_n(c)`
generates a frame over `Λ`. -/
theorem theoremA_necessity_V (hBK : BoundedKernelCriterion) (hMC : MetaplecticCovariance)
    (hDN : DensityNecessity) {c : ℂ} (hc : 0 < c.re) (n : ℕ) (Λ : Lattice)
    (hall : ∀ g ∈ V n c, g ≠ 0 → IsFrame (fun _ : Unit => g) Λ) :
    Λ.area < 1 ∧ ∀ p q : ℕ, Nat.Coprime p q → Λ.area = (p : ℝ) / q → n < q - p :=
  theoremA_necessity hBK hMC hDN hc n Λ fun _ hP hdeg =>
    hall _ (polyGauss_mem_V hdeg) (polyGauss_ne_zero hP)

/-- Theorem A, necessity, with the conclusion in the paper's form:
`0 < δ < 1` and (`δ ∉ ℚ`, or `δ = p/q` reduced with `q − p > n`). -/
theorem theoremA_necessity_paper (hBK : BoundedKernelCriterion) (hMC : MetaplecticCovariance)
    (hDN : DensityNecessity) {c : ℂ} (hc : 0 < c.re) (n : ℕ) (Λ : Lattice)
    (hall : ∀ g ∈ V n c, g ≠ 0 → IsFrame (fun _ : Unit => g) Λ) :
    0 < Λ.area ∧ Λ.area < 1 ∧ (Irrational Λ.area ∨
      ∃ p q : ℕ, Nat.Coprime p q ∧ Λ.area = (p : ℝ) / q ∧ n < q - p) := by
  obtain ⟨h1, h2⟩ := theoremA_necessity_V hBK hMC hDN hc n Λ hall
  refine ⟨Λ.area_pos, h1, ?_⟩
  by_cases hirr : Irrational Λ.area
  · exact Or.inl hirr
  · obtain ⟨p, q, hcop, harea⟩ := exists_coprime_of_not_irrational Λ.area_pos hirr
    exact Or.inr ⟨p, q, hcop, harea, h2 p q hcop harea⟩

/-- The contrapositive of Theorem A's necessity: when `δ ≥ 1`, or `δ = p/q` is reduced with
`q − p ≤ n`, some nonzero polynomial of degree `≤ n` gives no frame. -/
theorem theoremA_exists_nonframe (hBK : BoundedKernelCriterion) (hMC : MetaplecticCovariance)
    (hDN : DensityNecessity) {c : ℂ} (hc : 0 < c.re) {n : ℕ} (Λ : Lattice)
    (h : 1 ≤ Λ.area ∨ ∃ p q : ℕ, Nat.Coprime p q ∧ Λ.area = (p : ℝ) / q ∧ q - p ≤ n) :
    ∃ P : ℂ[X], P ≠ 0 ∧ P.natDegree ≤ n ∧ ¬ IsFrame (fun _ : Unit => polyGauss c P) Λ := by
  by_contra hne
  push Not at hne
  obtain ⟨h1, h2⟩ := theoremA_necessity hBK hMC hDN hc n Λ hne
  rcases h with h | ⟨p, q, hcop, harea, hle⟩
  · linarith
  · have h3 := h2 p q hcop harea
    omega

end Frames
