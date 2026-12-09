import FramesAudit.Basic

/-!
# B3. Combinatorial core of Lemma 3.1 (lower bound)

Roadmap item B3. In the proof of Lemma 3.1 the Wronskian of `N` functions vanishes at `ζ` to order
`∑_{e ∈ E} e − N(N−1)/2`, where `E` is the set of `N` rank-increase indices, and `E` avoids the
set `D = {d₁ < ⋯ < d_r}` of highest orders of the `r` relations. The paper then minimizes over
such `E`.

Proved here:

* `sum_card_filter_lt`: `∑_{e ∈ E} #{x ∈ E : x < e} = 0 + 1 + ⋯ + (|E| − 1)`.
* `card_filter_lt_add_card_gap`: for `e : ℕ`, `#{x ∈ E : x < e} + #{x < e : x ∉ E} = e`.
* `jetMult_le_sum_sub` (the inequality used in Lemma 3.1): if `d` is strictly increasing and the
  finite set `E ⊆ ℕ` avoids every `d s`, then `m_{|E|} + ∑_{i < |E|} i ≤ ∑_{e ∈ E} e`, that is,
  `∑_{e ∈ E} e − N(N−1)/2 ≥ m_N` with `N = |E|`.

The proof is the paper's count: each `e ∈ E` exceeds `#{x ∈ E : x < e}` by at least the number of
`d s` below `e`; exchanging the order of summation, each `d s` lies below at least
`N − (d s − s)` elements of `E`, because only `d s − s` integers below `d s` avoid `D`.

What this file does NOT prove: that the minimum is attained by the first `N` elements of `ℕ \ D`
(the sharpness remark, not used later), or anything about Wronskians (item E4).
-/

namespace Frames

open Finset

/-- `∑_{e ∈ E} #{x ∈ E : x < e} = 0 + 1 + ⋯ + (|E| − 1)`. -/
theorem sum_card_filter_lt (E : Finset ℕ) :
    ∑ e ∈ E, (E.filter (fun x => x < e)).card = ∑ i ∈ range E.card, i := by
  induction E using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hna : a ∉ s := fun h => lt_irrefl a (ha a h)
    have h1 : ((insert a s).filter (fun x => x < a)).card = s.card := by
      congr 1
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hx | hx, hlt⟩
        · exact absurd (hx ▸ hlt) (lt_irrefl a)
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, ha x hx⟩
    have h2 : ∑ e ∈ s, ((insert a s).filter (fun x => x < e)).card
        = ∑ e ∈ s, (s.filter (fun x => x < e)).card := by
      apply sum_congr rfl
      intro e he
      congr 1
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hx | hx, hlt⟩
        · exact absurd (lt_trans (hx ▸ hlt) (ha e he)) (lt_irrefl a)
        · exact ⟨hx, hlt⟩
      · rintro ⟨hx, hlt⟩
        exact ⟨Or.inr hx, hlt⟩
    have h3 : ∑ e ∈ insert a s, ((insert a s).filter (fun x => x < e)).card
        = ((insert a s).filter (fun x => x < a)).card
          + ∑ e ∈ s, ((insert a s).filter (fun x => x < e)).card :=
      sum_insert hna
    have h4 : ∑ i ∈ range (insert a s).card, i = ∑ i ∈ range s.card, i + s.card := by
      rw [card_insert_of_notMem hna]
      exact sum_range_succ (fun i => i) s.card
    rw [h3, h1, h2, ih, h4]
    omega

/-- `#{x ∈ E : x < e} + #{x < e : x ∉ E} = e`. -/
theorem card_filter_lt_add_card_gap (E : Finset ℕ) (e : ℕ) :
    (E.filter (fun x => x < e)).card + ((range e).filter (fun x => ¬ x ∈ E)).card = e := by
  have h := card_filter_add_card_filter_not (s := range e) (fun x => x ∈ E)
  have h1 : (range e).filter (fun x => x ∈ E) = E.filter (fun x => x < e) := by
    ext x
    simp only [mem_filter, mem_range]
    exact and_comm
  rw [h1, card_range] at h
  exact h

/-- The inequality of Lemma 3.1: if `E` avoids the strictly increasing profile `d`, then
`∑_{e ∈ E} e − N(N−1)/2 ≥ m_N` with `N = |E|`. -/
theorem jetMult_le_sum_sub {r : ℕ} (d : Fin r → ℕ) (hd : StrictMono d) (E : Finset ℕ)
    (hE : ∀ e ∈ E, ∀ s, e ≠ d s) :
    jetMult d E.card + ∑ i ∈ range E.card, i ≤ ∑ e ∈ E, e := by
  have hsplit : ∑ e ∈ E, e
      = ∑ i ∈ range E.card, i + ∑ e ∈ E, ((range e).filter (fun x => ¬ x ∈ E)).card := by
    rw [← sum_card_filter_lt, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => (card_filter_lt_add_card_gap E e).symm
  have hgap : ∀ e ∈ E, (univ.filter fun s : Fin r => d s < e).card
      ≤ ((range e).filter (fun x => ¬ x ∈ E)).card := by
    intro e _
    apply card_le_card_of_injOn d
    · intro s hs
      rw [mem_coe, mem_filter] at hs
      rw [mem_coe, mem_filter, mem_range]
      exact ⟨hs.2, fun h => hE _ h s rfl⟩
    · exact fun _ _ _ _ h => hd.injective h
  have hcomm : ∑ e ∈ E, (univ.filter fun s : Fin r => d s < e).card
      = ∑ s : Fin r, (E.filter fun e => d s < e).card := by
    simp only [card_filter]
    exact sum_comm
  have hper : ∀ s : Fin r, E.card + (s : ℕ) - d s ≤ (E.filter fun e => d s < e).card := by
    intro s
    have h1 := card_filter_add_card_filter_not (s := E) (fun e => d s < e)
    have h2 := card_filter_add_card_filter_not (s := range (d s)) (fun x => ∀ t, x ≠ d t)
    rw [card_range] at h2
    have h3 : (E.filter fun e => ¬ d s < e).card
        ≤ ((range (d s)).filter fun x => ∀ t, x ≠ d t).card := by
      apply card_le_card
      intro x hx
      rw [mem_filter] at hx
      rw [mem_filter, mem_range]
      exact ⟨lt_of_le_of_ne (not_lt.mp hx.2) (hE x hx.1 s), hE x hx.1⟩
    have h4 : (s : ℕ) ≤ ((range (d s)).filter fun x => ¬ ∀ t, x ≠ d t).card := by
      calc (s : ℕ) = (Iio s).card := (Fin.card_Iio s).symm
        _ ≤ _ := by
          apply card_le_card_of_injOn d
          · intro t ht
            rw [mem_coe, mem_Iio] at ht
            rw [mem_coe, mem_filter, mem_range]
            exact ⟨hd ht, fun h => h t rfl⟩
          · exact fun _ _ _ _ h => hd.injective h
    omega
  have hA : jetMult d E.card ≤ ∑ s : Fin r, (E.filter fun e => d s < e).card := by
    unfold jetMult
    exact sum_le_sum fun s _ => hper s
  have hB : ∑ e ∈ E, (univ.filter fun s : Fin r => d s < e).card
      ≤ ∑ e ∈ E, ((range e).filter (fun x => ¬ x ∈ E)).card :=
    sum_le_sum hgap
  rw [← hcomm] at hA
  omega

end Frames
