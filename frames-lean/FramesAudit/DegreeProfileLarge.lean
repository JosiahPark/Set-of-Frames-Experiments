import FramesAudit.DegreeProfile

/-!
# B4. The large-`N` form of `m_N`

Roadmap item B4.

Proved here:

* `jetMult_eq_of_le`: `m_N = rN − μ` as soon as `N ≥ d_s − s` for every `s` (in the paper's
  `1`-based indexing, `N + s − 1 ≥ d_s`). Every summand `max{0, N + s − 1 − d_s}` is then the
  untruncated difference. The proof of Theorem D uses this for irrational areas
  ("`m_N = rN − μ` for all sufficiently large `N`").
* `jetMult_eventually_eq`: for every profile there is `N₀` with `m_N = rN − μ` for all `N ≥ N₀`.
* `jetMult_missingProfile_eq`: for the profile `0, …, r − 2, r`, `m_N = rN − μ` for every `N ≥ 1`
  (deduced from `jetMult_missingProfile` and `profileMu_missingProfile` of item B1).

What this file does NOT prove: anything about Wronskians or frames.
-/

namespace Frames

open Finset

/-- `m_N = rN − μ` once `d s ≤ N + s` for every (`0`-based) index `s`. -/
theorem jetMult_eq_of_le {r : ℕ} (d : Fin r → ℕ) (N : ℕ) (h : ∀ s : Fin r, d s ≤ N + (s : ℕ)) :
    (jetMult d N : ℤ) = (r : ℤ) * N - profileMu d := by
  have h' : (r : ℤ) * N - profileMu d = ∑ s : Fin r, ((N : ℤ) + ((s : ℕ) : ℤ) - (d s : ℤ)) := by
    rw [profileMu, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h', jetMult, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro s _
  have := h s
  omega

/-- For every profile, `m_N = rN − μ` for all sufficiently large `N`. -/
theorem jetMult_eventually_eq {r : ℕ} (d : Fin r → ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (jetMult d N : ℤ) = (r : ℤ) * N - profileMu d := by
  refine ⟨∑ s : Fin r, d s, fun N hN => jetMult_eq_of_le d N fun s => ?_⟩
  have : d s ≤ ∑ t : Fin r, d t :=
    Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  omega

/-- For the profile `0, …, r − 2, r` (here `r = k + 1`): `m_N = rN − μ` for every `N ≥ 1`. -/
theorem jetMult_missingProfile_eq (k N : ℕ) (hN : 1 ≤ N) :
    (jetMult (missingProfile (k + 1)) N : ℤ)
      = ((k + 1 : ℕ) : ℤ) * N - profileMu (missingProfile (k + 1)) := by
  have h : ((jetMult (missingProfile (k + 1)) N : ℕ) : ℤ) + 1 = ((k : ℤ) + 1) * N := by
    exact_mod_cast jetMult_missingProfile k N hN
  rw [profileMu_missingProfile]
  push_cast
  linear_combination h

end Frames
