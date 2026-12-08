import FramesAudit.DegreeProfile

/-!
# B2. Lattice-area arithmetic of Theorems A and E

Roadmap item B2. Lattice areas are rationals `δ = p / q` here. These are the arithmetic steps
that turn the criterion of Theorem D (`m_q > p`) into the regions stated in Theorems A and E.
They also connect the paper's form of the first-Hermite answer to the Lyubarskii–Nes form.

Proved here:

* `lt_jetMult_missing_iff`: for the profile of `𝒰_r` (`r = k + 1`) and any `q ≥ 1`,
  `m_q > p ⟺ p/q < r ∧ p/q ≠ r − 1/q`. This is the passage from Theorem D to the region of
  Theorem E at rational areas. Coprimality is not needed.
* `one_lt_sub_iff_forall_ne`: for coprime `0 < p < q`,
  `q − p > 1 ⟺ p/q ≠ 1 − 1/N` for every `N ≥ 2`. With `n = 1` this is the equivalence between the
  rational part of Theorem A ("`q − p > 1`") and the form of the Faulhuber–Petersen /
  Lyubarskii–Nes answer for `h₁` ("`ab ≠ 1 − 1/N`").

What this file does NOT prove: any frame statement. It is only the arithmetic of the regions.
-/

namespace Frames

/-- Theorem E region at rational areas: for `𝒰_r` with `r = k + 1`,
`m_q > p ⟺ p/q < r ∧ p/q ≠ r − 1/q`. -/
theorem lt_jetMult_missing_iff (k p q : ℕ) (hq : 0 < q) :
    p < jetMult (missingProfile (k + 1)) q ↔
      ((p : ℚ) / q < ((k + 1 : ℕ) : ℚ) ∧ (p : ℚ) / q ≠ ((k + 1 : ℕ) : ℚ) - 1 / q) := by
  have hm := jetMult_missingProfile k q hq
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1 : (p : ℚ) / q < ((k + 1 : ℕ) : ℚ) ↔ p < (k + 1) * q := by
    rw [div_lt_iff₀ (by exact_mod_cast hq)]
    norm_cast
  have h2 : (p : ℚ) / q = ((k + 1 : ℕ) : ℚ) - 1 / q ↔ p + 1 = (k + 1) * q := by
    rw [div_eq_iff hq', sub_mul, one_div, inv_mul_cancel₀ hq']
    constructor
    · intro h
      have h' : ((p + 1 : ℕ) : ℚ) = (((k + 1) * q : ℕ) : ℚ) := by
        push_cast at h ⊢
        linear_combination h
      exact_mod_cast h'
    · intro h
      have h' : ((p + 1 : ℕ) : ℚ) = (((k + 1) * q : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at h' ⊢
      linear_combination h'
  rw [ne_eq, h1, h2]
  constructor
  · intro h
    exact ⟨by omega, by omega⟩
  · rintro ⟨ha, hb⟩
    omega

/-- For coprime `0 < p < q`: `q − p > 1` exactly when `p/q` is not of the form `1 − 1/N`, `N ≥ 2`. -/
theorem one_lt_sub_iff_forall_ne (p q : ℕ) (hp : 0 < p) (hpq : p < q) (hcop : Nat.Coprime p q) :
    1 < q - p ↔ ∀ N : ℕ, 2 ≤ N → (p : ℚ) / q ≠ 1 - 1 / N := by
  have hq0 : 0 < q := by omega
  have hq : (q : ℚ) ≠ 0 := by exact_mod_cast hq0.ne'
  constructor
  · intro h N hN heq
    have hN' : (N : ℚ) ≠ 0 := by
      have : 0 < N := by omega
      exact_mod_cast this.ne'
    -- Clear denominators: `p N = q (N − 1)`.
    have key : p * N = q * (N - 1) := by
      have e := heq
      rw [div_eq_iff hq] at e
      have hinv : (N : ℚ) * (1 / N) = 1 := by
        rw [mul_one_div, div_self hN']
      have h1 : (p : ℚ) * N = q * ((N : ℚ) - 1) := by
        linear_combination (N : ℚ) * e - (q : ℚ) * hinv
      have h2 : ((p * N : ℕ) : ℚ) = ((q * (N - 1) : ℕ) : ℚ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        exact h1
      exact_mod_cast h2
    -- `q ∣ p N` and `gcd(q, p) = 1` give `q ∣ N`.
    have hqN : q ∣ N := by
      have hd : q ∣ p * N := ⟨N - 1, key⟩
      have hd' : q ∣ N * p := by rw [Nat.mul_comm]; exact hd
      have hc : Nat.Coprime q p := hcop.symm
      first
        | exact hc.dvd_of_dvd_mul_left hd
        | exact hc.dvd_of_dvd_mul_left hd'
        | exact hc.dvd_of_dvd_mul_right hd
        | exact hc.dvd_of_dvd_mul_right hd'
    obtain ⟨t, rfl⟩ := hqN
    have ht : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · simp [h0] at hN
      · exact h0
    -- `p (q t) = q (q t − 1)` gives `p t = q t − 1`, so `(q − p) t = 1`.
    have k2 : q * (p * t) = q * (q * t - 1) := by
      rw [← key]
      ring
    have k3 : p * t = q * t - 1 := Nat.eq_of_mul_eq_mul_left hq0 k2
    have k4 : (q - p) * t = 1 := by
      rw [Nat.sub_mul]
      omega
    have k5 : 2 * 1 ≤ (q - p) * t := Nat.mul_le_mul (by omega) ht
    omega
  · intro h
    by_contra hle
    have hq1 : q = p + 1 := by omega
    subst hq1
    have hne : (p : ℚ) + 1 ≠ 0 := by positivity
    apply h (p + 1) (by omega)
    push_cast
    rw [eq_sub_iff_add_eq, div_add_div_same, div_self hne]

end Frames
