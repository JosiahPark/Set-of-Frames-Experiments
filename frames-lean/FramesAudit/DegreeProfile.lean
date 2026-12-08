import FramesAudit.Basic

/-!
# B1. Arithmetic of echelon-degree profiles

Roadmap item B1. The closed forms of `m_N` and `μ` used in §3 and §6 of the paper.

Proved here:

* `jetMult_scalar`: for one window of degree `n`, `m_N = max{0, N − n}`. This is the scalar case
  `r = 1` at the end of the proof of Theorem D ("`m_q = max{0, q − n}`").
* `le_jetMult`: `m_N ≥ rN − μ` for every profile. This is the inequality "`m_q ≥ rq − μ`" that
  turns the criterion `m_q > p` of Theorem D into the simpler sufficient condition `rq − p > μ`.
* `jetMult_missingProfile`, `profileMu_missingProfile`: for the profile `0, 1, …, r − 2, r` of
  `𝒰_r`, `m_N = rN − 1` for every `N ≥ 1`, and `μ = 1` (first sentence of §6).

What this file does NOT prove: that `jetMult` is the Wronskian vanishing order (Lemma 3.1, items
B3 and E4), or any statement about frames. Strict monotonicity of the profile is not needed here.
-/

namespace Frames

open Finset

/-- One window of degree `n`: `m_N = max{0, N − n}` (truncated subtraction). -/
theorem jetMult_scalar (n N : ℕ) : jetMult (fun _ : Fin 1 => n) N = N - n := by
  simp [jetMult]

/-- `m_N ≥ rN − μ`, for every profile. -/
theorem le_jetMult {r : ℕ} (d : Fin r → ℕ) (N : ℕ) :
    (r : ℤ) * N - profileMu d ≤ (jetMult d N : ℤ) := by
  have h : (r : ℤ) * N - profileMu d = ∑ s : Fin r, ((N : ℤ) + ((s : ℕ) : ℤ) - (d s : ℤ)) := by
    rw [profileMu, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h, jetMult, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro s _
  omega

/-- For the profile `0, 1, …, r − 2, r` (here `r = k + 1`): `m_N + 1 = rN` for every `N ≥ 1`,
that is, `m_N = rN − 1`. -/
theorem jetMult_missingProfile (k N : ℕ) (hN : 1 ≤ N) :
    jetMult (missingProfile (k + 1)) N + 1 = (k + 1) * N := by
  have h1 : ∀ i : Fin k,
      N + ((Fin.castSucc i : Fin (k + 1)) : ℕ) - missingProfile (k + 1) (Fin.castSucc i) = N := by
    intro i
    have hi : (i : ℕ) < k := i.isLt
    show N + (i : ℕ) - (if (i : ℕ) + 1 = k + 1 then k + 1 else (i : ℕ)) = N
    split_ifs <;> omega
  have h2 : N + ((Fin.last k : Fin (k + 1)) : ℕ) - missingProfile (k + 1) (Fin.last k) = N - 1 := by
    show N + k - (if k + 1 = k + 1 then k + 1 else k) = N - 1
    rw [if_pos rfl]
    omega
  rw [jetMult, Fin.sum_univ_castSucc, Finset.sum_congr rfl (fun i _ => h1 i), h2,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  calc k * N + (N - 1) + 1 = k * N + N := by rw [Nat.add_assoc, Nat.sub_add_cancel hN]
    _ = (k + 1) * N := by ring

/-- For the profile `0, 1, …, r − 2, r` (here `r = k + 1`): `μ = 1`. -/
theorem profileMu_missingProfile (k : ℕ) : profileMu (missingProfile (k + 1)) = 1 := by
  have h1 : ∀ i : Fin k,
      ((missingProfile (k + 1) (Fin.castSucc i) : ℕ) : ℤ)
        - (((Fin.castSucc i : Fin (k + 1)) : ℕ) : ℤ) = 0 := by
    intro i
    have hi : (i : ℕ) < k := i.isLt
    show (((if (i : ℕ) + 1 = k + 1 then k + 1 else (i : ℕ)) : ℕ) : ℤ) - ((i : ℕ) : ℤ) = 0
    split_ifs <;> omega
  have h2 : ((missingProfile (k + 1) (Fin.last k) : ℕ) : ℤ)
      - (((Fin.last k : Fin (k + 1)) : ℕ) : ℤ) = 1 := by
    show (((if k + 1 = k + 1 then k + 1 else k) : ℕ) : ℤ) - ((k : ℕ) : ℤ) = 1
    rw [if_pos rfl]
    omega
  rw [profileMu, Fin.sum_univ_castSucc, Finset.sum_congr rfl (fun i _ => h1 i), h2,
    Finset.sum_const_zero, zero_add]

end Frames
