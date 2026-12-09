import FramesAudit.Basic

/-!
# C3–C4. Dimension counts in the proofs of Theorems C and E

Roadmap items C3 and C4 (pure arithmetic). §5 of the paper uses two reflections on the `m`-dimensional
space of sequences with `c (k + m) = σ c k`, `σ = ±1`:

* the reflection `c ↦ c(−·)`, with trace `t_m(σ) = 1` (`m` odd) and `1 + σ` (`m` even);
* the half-period reflection `y_j ↦ y_{−j−1}`, with trace `t̃_m(σ) = σ` (`m` odd) and `0`
  (`m` even);

and an involution with trace `t` on an `m`-dimensional space has `η`-eigenspace of dimension
`(m + η t)/2`. Here these are definitions (`reflTrace`, `halfReflTrace`, `eigDim`); that they are
the traces and eigenspace dimensions is roadmap items C1–C2, not proved here.

Proved here, with `n = q − p` and `q = p + n`:

* `theoremC_counts_even`: for `n = 2k` with `p` odd (forced by coprimality), the input dimension
  `m = eigDim p 1 (t_p(−1)) = (p+1)/2` and the output dimension
  `ℓ = eigDim q 1 (t̃_q(−1)) = (q−1)/2` satisfy `ℓ = m + k − 1`.
* `theoremC_counts_odd`: for `n = 2k + 1` (`σ = η = 1`), `m = (p + t_p(1))/2` and
  `ℓ = (q − t_q(1))/2` satisfy `ℓ = m + k − 1`, whatever the parity of `p`.
* `theoremC_counts_k_zero`: for `n = 1` (`k = 0`) there are fewer output coordinates than input
  coordinates (`ℓ < m`), the case where the paper finds a kernel directly.

These are the `(m + k − 1) × m` shapes fed to Lemma 5.1 with a `(k+1)`-dimensional parameter space.
(A window of parity `ε` with input parity `η` has outputs in the `ηε`-eigenspace: for `n` even,
`ε = 1`; for `n` odd, `ε = −1`, which is the sign in `ℓ = (q − t_q(1))/2`.)

For Theorem E (§6), with `r` windows `h₀, …, h_{r−2}, h_r`:

* `missingParitySum_eq`: the window-parity sum `E_r = ∑ (−1)^{d_s}` over the profile
  `0, …, r−2, r` is `−1` for `r` odd and `2` for `r` even.
* `theoremE_excess_odd`, `theoremE_excess_even_even`, `theoremE_excess_even_odd`: at `p = rq − 1`,
  with the paper's three choices of `(x, σ, η)`, the input dimension `(p + η t_p(σ))/2` exceeds the
  total permissible output dimension `(rq + η E_r t)/2` (`t = t_q(σ)` at `x = 0`, `t = t̃_q(σ)` at
  `x = α/2`) by exactly one.
* `theoremE_excess_critical_odd`, `theoremE_excess_critical_even`: the same excess of one at the
  critical area `δ = r` (`p = r`, `q = 1`, `x = 0`).

The total output dimension is taken in the paper's closed form `(rq + η E_r t)/2`
(`totalOutDim`); that it equals the sum over windows of `(q + η ε_s t)/2` is not proved here.

What this file does NOT prove: the trace formulas (C1–C2), Lemma 5.1, that an excess of input
dimension produces a common bounded kernel, or any frame statement.
-/

namespace Frames

/-- `t_m(σ)`: trace of `c ↦ c(−·)` on `σ`-twisted `m`-periodic sequences. -/
def reflTrace (m : ℕ) (σ : ℤ) : ℤ := if m % 2 = 1 then 1 else 1 + σ

/-- `t̃_m(σ)`: trace of the half-period reflection `y_j ↦ y_{−j−1}`. -/
def halfReflTrace (m : ℕ) (σ : ℤ) : ℤ := if m % 2 = 1 then σ else 0

/-- `(m + η t)/2`: dimension of the `η`-eigenspace of an involution of trace `t` on `ℂᵐ`. -/
def eigDim (m : ℕ) (η t : ℤ) : ℤ := ((m : ℤ) + η * t) / 2

theorem theoremC_counts_even (p k : ℕ) (hp : p % 2 = 1) :
    eigDim p 1 (reflTrace p (-1)) = ((p : ℤ) + 1) / 2 ∧
    eigDim (p + 2 * k) 1 (halfReflTrace (p + 2 * k) (-1)) = ((p + 2 * k : ℕ) - 1 : ℤ) / 2 ∧
    eigDim (p + 2 * k) 1 (halfReflTrace (p + 2 * k) (-1))
      = eigDim p 1 (reflTrace p (-1)) + k - 1 := by
  simp only [eigDim, reflTrace, halfReflTrace]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega

theorem theoremC_counts_odd (p k : ℕ) :
    eigDim (p + 2 * k + 1) (-1) (reflTrace (p + 2 * k + 1) 1)
      = eigDim p 1 (reflTrace p 1) + k - 1 := by
  simp only [eigDim, reflTrace]
  split_ifs <;> omega

theorem theoremC_counts_k_zero (p : ℕ) :
    eigDim (p + 1) (-1) (reflTrace (p + 1) 1) < eigDim p 1 (reflTrace p 1) := by
  simp only [eigDim, reflTrace]
  split_ifs <;> omega

/-! ### C4: Theorem E -/

theorem sum_range_neg_one_pow (k : ℕ) :
    ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i = if k % 2 = 0 then 0 else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd k with h | h
    · have h1 : k % 2 = 0 := Nat.even_iff.mp h
      rw [h.neg_one_pow]
      split_ifs <;> omega
    · have h1 : k % 2 = 1 := Nat.odd_iff.mp h
      rw [h.neg_one_pow]
      split_ifs <;> omega

/-- `E_r = ∑_s (−1)^{d_s}`: the sum of the parities of `h₀, …, h_{r−2}, h_r`. -/
def missingParitySum (r : ℕ) : ℤ := ∑ s : Fin r, (-1 : ℤ) ^ (missingProfile r s)

theorem missingParitySum_eq (k : ℕ) :
    missingParitySum (k + 1) = if (k + 1) % 2 = 1 then -1 else 2 := by
  have h1 : ∀ i : Fin k,
      (-1 : ℤ) ^ (missingProfile (k + 1) (Fin.castSucc i)) = (-1) ^ (i : ℕ) := by
    intro i
    have hi : (i : ℕ) < k := i.isLt
    rw [missingProfile_apply, Fin.coe_castSucc, if_neg (by omega)]
  have h2 : (-1 : ℤ) ^ (missingProfile (k + 1) (Fin.last k)) = (-1) ^ (k + 1) := by
    rw [missingProfile_apply, Fin.val_last, if_pos rfl]
  have h3 : ∑ i : Fin k, (-1 : ℤ) ^ (i : ℕ) = ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i :=
    Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i) k
  rw [missingParitySum, Fin.sum_univ_castSucc, Finset.sum_congr rfl (fun i _ => h1 i), h2, h3,
    sum_range_neg_one_pow, pow_succ]
  rcases Nat.even_or_odd k with h | h
  · have h4 : k % 2 = 0 := Nat.even_iff.mp h
    rw [h.neg_one_pow]
    split_ifs <;> omega
  · have h4 : k % 2 = 1 := Nat.odd_iff.mp h
    rw [h.neg_one_pow]
    split_ifs <;> omega

/-- The paper's closed form `(rq + η E t)/2` of the total permissible output dimension. -/
def totalOutDim (r q : ℕ) (η E t : ℤ) : ℤ := (((r * q : ℕ) : ℤ) + η * E * t) / 2

/-- `r` odd, `x = 0`, `σ = η = 1`. -/
theorem theoremE_excess_odd (k q p : ℕ) (hr : (k + 1) % 2 = 1) (hp : p + 1 = (k + 1) * q) :
    eigDim p 1 (reflTrace p 1)
      - totalOutDim (k + 1) q 1 (missingParitySum (k + 1)) (reflTrace q 1) = 1 := by
  have h2 := Nat.mul_mod (k + 1) q 2
  rw [missingParitySum_eq, if_pos hr]
  simp only [eigDim, totalOutDim, reflTrace]
  generalize (k + 1) * q = N at hp h2 ⊢
  rcases Nat.mod_two_eq_zero_or_one q with hq | hq <;> rw [hr, hq] at h2 <;> split_ifs <;> omega

/-- `r` and `q` even, `x = 0`, `σ = 1`, `η = −1`. -/
theorem theoremE_excess_even_even (k q p : ℕ) (hr : (k + 1) % 2 = 0) (hq : q % 2 = 0)
    (hp : p + 1 = (k + 1) * q) :
    eigDim p (-1) (reflTrace p 1)
      - totalOutDim (k + 1) q (-1) (missingParitySum (k + 1)) (reflTrace q 1) = 1 := by
  have h2 := Nat.mul_mod (k + 1) q 2
  rw [missingParitySum_eq, if_neg (by omega)]
  simp only [eigDim, totalOutDim, reflTrace]
  generalize (k + 1) * q = N at hp h2 ⊢
  rw [hr, hq] at h2
  split_ifs <;> omega

/-- `r` even, `q` odd, `x = α/2`, `σ = −1`, `η = 1`. -/
theorem theoremE_excess_even_odd (k q p : ℕ) (hr : (k + 1) % 2 = 0) (hq : q % 2 = 1)
    (hp : p + 1 = (k + 1) * q) :
    eigDim p 1 (reflTrace p (-1))
      - totalOutDim (k + 1) q 1 (missingParitySum (k + 1)) (halfReflTrace q (-1)) = 1 := by
  have h2 := Nat.mul_mod (k + 1) q 2
  rw [missingParitySum_eq, if_neg (by omega)]
  simp only [eigDim, totalOutDim, reflTrace, halfReflTrace]
  generalize (k + 1) * q = N at hp h2 ⊢
  rw [hr, hq] at h2
  split_ifs <;> omega

/-- Critical area `δ = r`, `r` odd: `p = r`, `q = 1`, `x = 0`, `(σ, η) = (1, 1)`. -/
theorem theoremE_excess_critical_odd (k : ℕ) (hr : (k + 1) % 2 = 1) :
    eigDim (k + 1) 1 (reflTrace (k + 1) 1)
      - totalOutDim (k + 1) 1 1 (missingParitySum (k + 1)) (reflTrace 1 1) = 1 := by
  rw [missingParitySum_eq, if_pos hr]
  simp only [eigDim, totalOutDim, reflTrace, Nat.mul_one]
  split_ifs <;> omega

/-- Critical area `δ = r`, `r` even: `p = r`, `q = 1`, `x = 0`, `(σ, η) = (−1, −1)`. -/
theorem theoremE_excess_critical_even (k : ℕ) (hr : (k + 1) % 2 = 0) :
    eigDim (k + 1) (-1) (reflTrace (k + 1) (-1))
      - totalOutDim (k + 1) 1 (-1) (missingParitySum (k + 1)) (reflTrace 1 (-1)) = 1 := by
  rw [missingParitySum_eq, if_neg (by omega)]
  simp only [eigDim, totalOutDim, reflTrace, Nat.mul_one]
  split_ifs <;> omega

end Frames
