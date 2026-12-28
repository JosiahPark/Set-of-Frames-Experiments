import FramesAudit.KeyInequality
import FramesAudit.DegreeProfileLarge

/-!
# F1. Theorem D, the multiwindow degree-profile criterion (conditional)

Roadmap item F1. Theorem D of the paper: let `d_1 < ⋯ < d_r` be degrees occurring in the span of
the polynomials `Pᵢ`, and `ℜc > 0`. The system with windows `Pᵢ e^{−ct²}` over a lattice of area `δ`
is a frame if `δ` is irrational and `δ < r`, or if `δ = p/q` in lowest terms and `m_q > p`.

Proved here:

* `kernel_eq_zero_of_profile`: on `αℤ × βℤ` with `αβ` as above, every bounded kernel vanishes
  (no named hypothesis).
* `theoremD_rect`: hence a frame on `αℤ × βℤ`, from `BoundedKernelCriterion` (Lemma 2.1).
* `theoremD`: on every lattice, from `BoundedKernelCriterion` and `MetaplecticCovariance`.

Conditional on the named inputs `BoundedKernelCriterion` (Lemma 2.1) and `MetaplecticCovariance`
(§2), which are not proved (roadmap A3).

What this file does NOT prove: either named input, or any necessity statement.
-/

namespace Frames

open Polynomial

/-- The area condition of Theorem D. -/
def ProfileArea {r : ℕ} (d : Fin r → ℕ) (δ : ℝ) : Prop :=
  (Irrational δ ∧ δ < r) ∨ ∃ p q : ℕ, Nat.Coprime p q ∧ 0 < q ∧ δ = (p : ℝ) / q ∧ p < jetMult d q

theorem kernel_eq_zero_of_profile {ι : Type} {c : ℂ} (hc : 0 < c.re) {Ps : ι → ℂ[X]}
    {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) {r : ℕ} {d : Fin r → ℕ} (hd : StrictMono d)
    (hmem : ∀ s, d s ∈ degreeSet (Submodule.span ℂ (Set.range Ps)))
    (harea : ProfileArea d (α * β)) {a : ℤ → ℂ} (hk : IsBoundedKernel c Ps α β x a) : a = 0 := by
  by_contra ha
  have hne : ∃ k, a k ≠ 0 := Function.ne_iff.mp ha
  obtain ⟨M, hM⟩ := hk.1
  have hb : 0 < (c / (β : ℂ) ^ 2).re := by
    rw [← Complex.ofReal_pow, Complex.div_ofReal_re]
    exact div_pos hc (pow_pos hβ 2)
  choose Q hQ0 hQd hQrel using fun s => exists_relation_of_kernel hc hβ hk (hmem s)
  have key : ∀ N : ℕ, (Function.Injective fun j : Fin N =>
      Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * ((α * β : ℝ) : ℂ)))) →
      (jetMult d N : ℝ) ≤ N * (α * β) := fun N hinj =>
    key_inequality hb hM hne (mul_pos hα hβ) hd Q hQ0 hQd hQrel N hinj
  rcases harea with ⟨hirr, hlt⟩ | ⟨p, q, hpq, hq, he, hm⟩
  · obtain ⟨N₀, hN₀⟩ := jetMult_eventually_eq d
    have hgap : 0 < (r : ℝ) - α * β := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((profileMu d : ℝ) / ((r : ℝ) - α * β))
    set N := max N₀ n with hN
    have h1 := key N (injective_exp_of_irrational hirr N)
    have h2 : (jetMult d N : ℝ) = (r : ℝ) * N - (profileMu d : ℝ) := by
      exact_mod_cast hN₀ N (le_max_left _ _)
    have h3 : (profileMu d : ℝ) < N * ((r : ℝ) - α * β) := by
      rw [← div_lt_iff₀ hgap]
      exact hn.trans_le (by exact_mod_cast le_max_right N₀ n)
    linarith
  · have hinj : Function.Injective fun j : Fin q =>
        Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * ((α * β : ℝ) : ℂ))) := by
      have h := injective_exp_of_rat (p := (p : ℤ)) (q := q) (N := q)
        (by simpa [Int.gcd] using hpq) le_rfl
      rw [he]
      simpa using h
    have h1 := key q hinj
    have h2 : (q : ℝ) * (α * β) = p := by
      rw [he]
      have : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      field_simp
    rw [h2] at h1
    have h3 : jetMult d q ≤ p := by exact_mod_cast h1
    omega

/-- **Theorem D on rectangular lattices** (conditional on Lemma 2.1). -/
theorem theoremD_rect (hBK : BoundedKernelCriterion) {ι : Type} [Fintype ι] {c : ℂ}
    (hc : 0 < c.re) (Ps : ι → ℂ[X]) (hP : ∃ i, Ps i ≠ 0) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {r : ℕ} {d : Fin r → ℕ} (hd : StrictMono d)
    (hmem : ∀ s, d s ∈ degreeSet (Submodule.span ℂ (Set.range Ps)))
    (harea : ProfileArea d (α * β)) :
    IsFrame (fun i => polyGauss c (Ps i)) (Lattice.rect α β hα.ne' hβ.ne') :=
  (hBK ι c hc Ps hP α β hα hβ).mpr fun _ _ hk =>
    kernel_eq_zero_of_profile hc hα hβ hd hmem harea hk

/-- A degree-preserving linear map keeps every degree of the span. -/
theorem mem_degreeSet_span_map {ι : Type} {Ps : ι → ℂ[X]} {T : ℂ[X] ≃ₗ[ℂ] ℂ[X]}
    (hT : ∀ P, (T P).natDegree = P.natDegree) {n : ℕ}
    (h : n ∈ degreeSet (Submodule.span ℂ (Set.range Ps))) :
    n ∈ degreeSet (Submodule.span ℂ (Set.range fun i => T (Ps i))) := by
  obtain ⟨P, hPm, hP0, hPd⟩ := h
  refine ⟨T P, ?_, (LinearEquiv.map_ne_zero_iff T).mpr hP0, (hT P).trans hPd⟩
  have e : (Set.range fun i => T (Ps i)) = (T : ℂ[X] →ₗ[ℂ] ℂ[X]) '' Set.range Ps := by
    rw [← Set.range_comp]
    rfl
  rw [e, Submodule.span_image]
  exact Submodule.mem_map_of_mem hPm

/-- **Theorem D** on every lattice (conditional on Lemma 2.1 and metaplectic covariance). -/
theorem theoremD (hBK : BoundedKernelCriterion) (hMC : MetaplecticCovariance) {ι : Type}
    [Fintype ι] {c : ℂ} (hc : 0 < c.re) (Ps : ι → ℂ[X]) (hP : ∃ i, Ps i ≠ 0) (Λ : Lattice)
    {r : ℕ} {d : Fin r → ℕ} (hd : StrictMono d)
    (hmem : ∀ s, d s ∈ degreeSet (Submodule.span ℂ (Set.range Ps)))
    (harea : ProfileArea d Λ.area) :
    IsFrame (fun i => polyGauss c (Ps i)) Λ := by
  obtain ⟨α, β, hα, hβ, c', T, he, hc', hT, hiff⟩ := hMC Λ c hc
  refine (hiff ι Ps).mpr (theoremD_rect hBK hc' _ ?_ hα hβ hd
    (fun s => mem_degreeSet_span_map hT.1 (hmem s)) (he ▸ harea))
  obtain ⟨i, hi⟩ := hP
  exact ⟨i, (LinearEquiv.map_ne_zero_iff T).mpr hi⟩

end Frames
