import FramesAudit.TheoremD
import FramesAudit.TheoremANecessity

/-!
# F2. Theorem A, sufficiency and the full equivalence (conditional)

Roadmap item F2. Theorem A of the paper: for `ℜc > 0`, `n ≥ 0` and a lattice of area `δ`, every
nonzero `g ∈ V_n(c)` generates a frame if and only if `0 < δ < 1` and either `δ ∉ ℚ` or `δ = p/q`
in lowest terms with `q − p > n`.

Proved here:

* `theoremA_sufficiency`: the "if" direction, the case `r = 1` of Theorem D.
* `rationalSufficiency`: the named hypothesis `RationalSufficiency` of `TheoremC.lean` follows from
  `BoundedKernelCriterion` and `MetaplecticCovariance`.
* `theoremC_exact_of_inputs`: Theorem C with degree exactly `q − p` from those two inputs alone.
* `theoremA`: the full equivalence, with the necessity of F5.

Conditional on `BoundedKernelCriterion` (Lemma 2.1) and `MetaplecticCovariance` (§2); necessity
also on `DensityNecessity` (density theorem and Balian–Low). None of the three is proved.

What this file does NOT prove: any of the named inputs, or Theorem B.
-/

namespace Frames

open Polynomial

/-- **Theorem A, sufficiency** (conditional on Lemma 2.1 and metaplectic covariance). -/
theorem theoremA_sufficiency (hBK : BoundedKernelCriterion) (hMC : MetaplecticCovariance) {c : ℂ}
    (hc : 0 < c.re) {n : ℕ} {P : ℂ[X]} (hP : P ≠ 0) (hdeg : P.natDegree ≤ n) (Λ : Lattice)
    (hlt : Λ.area < 1)
    (harea : Irrational Λ.area ∨
      ∃ p q : ℕ, Nat.Coprime p q ∧ Λ.area = (p : ℝ) / q ∧ n < q - p) :
    IsFrame (fun _ : Unit => polyGauss c P) Λ := by
  refine theoremD hBK hMC hc (fun _ : Unit => P) ⟨(), hP⟩ Λ (r := 1)
    (d := fun _ => P.natDegree) (Subsingleton.strictMono _)
    (fun _ => ⟨P, Submodule.subset_span ⟨(), rfl⟩, hP, rfl⟩) ?_
  rcases harea with hirr | ⟨p, q, hcop, he, hn⟩
  · exact Or.inl ⟨hirr, by simpa using hlt⟩
  · have hq : 0 < q := by omega
    refine Or.inr ⟨p, q, hcop, hq, he, ?_⟩
    rw [jetMult_scalar]
    omega

theorem rationalSufficiency (hBK : BoundedKernelCriterion) (hMC : MetaplecticCovariance) :
    RationalSufficiency := by
  intro c hc P hP Λ p q _ hpq hcop harea hdeg
  refine theoremA_sufficiency hBK hMC hc hP le_rfl Λ ?_ (Or.inr ⟨p, q, hcop, harea, hdeg⟩)
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [harea, div_lt_one hq]
  exact_mod_cast hpq

/-- **Theorem C** with degree exactly `q − p`, from Lemma 2.1 and metaplectic covariance. -/
theorem theoremC_exact_of_inputs (hBK : BoundedKernelCriterion) (hMC : MetaplecticCovariance)
    {c : ℂ} (hc : 0 < c.re) {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hcop : Nat.Coprime p q)
    (Λ : Lattice) (harea : Λ.area = (p : ℝ) / q) :
    ∃ P : ℂ[X], P.natDegree = q - p ∧ P.comp (-X) = (-1 : ℂ) ^ (q - p) • P ∧
      ¬ IsFrame (fun _ : Unit => polyGauss c P) Λ :=
  theoremC_exact' hBK hMC (rationalSufficiency hBK hMC) hc hp hpq hcop Λ harea

/-- **Theorem A** (conditional on Lemma 2.1, metaplectic covariance and the density theorem). -/
theorem theoremA (hBK : BoundedKernelCriterion) (hMC : MetaplecticCovariance)
    (hDN : DensityNecessity) {c : ℂ} (hc : 0 < c.re) (n : ℕ) (Λ : Lattice) :
    (∀ g ∈ V n c, g ≠ 0 → IsFrame (fun _ : Unit => g) Λ) ↔
      0 < Λ.area ∧ Λ.area < 1 ∧ (Irrational Λ.area ∨
        ∃ p q : ℕ, Nat.Coprime p q ∧ Λ.area = (p : ℝ) / q ∧ n < q - p) := by
  refine ⟨theoremA_necessity_paper hBK hMC hDN hc n Λ, ?_⟩
  rintro ⟨-, hlt, harea⟩ g hg hg0
  obtain ⟨P, hPm, rfl⟩ := Submodule.mem_map.mp hg
  have hP : P ≠ 0 := fun h => hg0 (by rw [h, map_zero])
  exact theoremA_sufficiency hBK hMC hc hP
    (natDegree_le_of_degree_le (mem_degreeLE.mp hPm)) Λ hlt harea

end Frames
