import FramesAudit.JetCount

/-!
# B3b. Sharpness of the combinatorial core of Lemma 3.1

Roadmap item B3b. Item B3a (`jetMult_le_sum_sub`) shows that every finite `E ⊆ ℕ` avoiding the
strictly increasing profile `d` satisfies `m_{|E|} + ∑_{i < |E|} i ≤ ∑_{e ∈ E} e`. Here the bound
is shown to be attained, so `m_N` is exactly the minimum of `∑_{e ∈ E} e − N(N−1)/2` over such `E`
with `|E| = N`.

Proved here:

* `IsInitialAvoiding d E`: `E` avoids every `d s`, and every `y < e ∈ E` that avoids `d` lies in
  `E`. These are exactly the sets of the first `N` elements of `ℕ \ D`, `D = {d s}`.
* `card_filter_lt_mem_profile`: exactly `s` elements of `D` lie below `d s`.
* `sum_eq_jetMult_of_initial`: for such `E`, `m_{|E|} + ∑_{i < |E|} i = ∑_{e ∈ E} e`.
* `exists_initialAvoiding`: for every `N` there is such an `E` with `|E| = N`.
* `jetMult_sharp`: for every `N` there is `E ⊆ ℕ \ D` with `|E| = N` and
  `m_N + ∑_{i < N} i = ∑_{e ∈ E} e`. With `jetMult_le_sum_sub` this is the sharpness remark.

The proof is the equality case of B3a: for an initial segment of `ℕ \ D`, the gaps below
`e ∈ E` are exactly the `d s` below `e`, and each `d s` lies below exactly `N + s − d s` elements
of `E` (truncated at `0`).

What this file does NOT prove: anything about Wronskians (item E4). The sharpness is not used
later in the paper.
-/

namespace Frames

open Finset

/-- `E` consists of the first `|E|` elements of `ℕ \ {d s}`. -/
def IsInitialAvoiding {r : ℕ} (d : Fin r → ℕ) (E : Finset ℕ) : Prop :=
  (∀ e ∈ E, ∀ s, e ≠ d s) ∧ ∀ e ∈ E, ∀ y, y < e → (∀ s, y ≠ d s) → y ∈ E

/-- Exactly `s` elements of the profile lie below `d s`. -/
theorem card_filter_lt_mem_profile {r : ℕ} (d : Fin r → ℕ) (hd : StrictMono d) (s : Fin r) :
    ((range (d s)).filter fun x => ¬ ∀ t, x ≠ d t).card = (s : ℕ) := by
  have h : (range (d s)).filter (fun x => ¬ ∀ t, x ≠ d t) = (Iio s).image d := by
    ext x
    simp only [mem_filter, mem_range, mem_image, mem_Iio, not_forall, not_not]
    constructor
    · rintro ⟨hx, t, rfl⟩
      exact ⟨t, hd.lt_iff_lt.mp hx, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨hd ht, t, rfl⟩
  rw [h, card_image_of_injective _ hd.injective, Fin.card_Iio]

/-- The bound of B3a is an equality for the first `N` elements of `ℕ \ D`. -/
theorem sum_eq_jetMult_of_initial {r : ℕ} (d : Fin r → ℕ) (hd : StrictMono d) (E : Finset ℕ)
    (hE : IsInitialAvoiding d E) :
    jetMult d E.card + ∑ i ∈ range E.card, i = ∑ e ∈ E, e := by
  obtain ⟨hav, hinit⟩ := hE
  have hsplit : ∑ e ∈ E, e
      = ∑ i ∈ range E.card, i + ∑ e ∈ E, ((range e).filter (fun x => ¬ x ∈ E)).card := by
    rw [← sum_card_filter_lt, ← sum_add_distrib]
    exact sum_congr rfl fun e _ => (card_filter_lt_add_card_gap E e).symm
  have hgap : ∀ e ∈ E, ((range e).filter (fun x => ¬ x ∈ E)).card
      = (univ.filter fun s : Fin r => d s < e).card := by
    intro e he
    have himg : (range e).filter (fun x => ¬ x ∈ E) = (univ.filter fun s : Fin r => d s < e).image d := by
      ext x
      simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨hx, hxE⟩
        by_contra hne
        push_neg at hne
        apply hxE
        refine hinit e he x hx ?_
        intro t hxt
        have hdt : d t < e := by rw [← hxt]; exact hx
        exact hne t hdt hxt.symm
      · rintro ⟨t, ht, rfl⟩
        exact ⟨ht, fun h => hav _ h t rfl⟩
    rw [himg, card_image_of_injective _ hd.injective]
  have hcomm : ∑ e ∈ E, (univ.filter fun s : Fin r => d s < e).card
      = ∑ s : Fin r, (E.filter fun e => d s < e).card := by
    simp only [card_filter]
    exact sum_comm
  have hper : ∀ s : Fin r, (E.filter fun e => d s < e).card = E.card + (s : ℕ) - d s := by
    intro s
    have h1 := card_filter_add_card_filter_not (s := E) (fun e => d s < e)
    have h2 := card_filter_add_card_filter_not (s := range (d s)) (fun x => ∀ t, x ≠ d t)
    rw [card_range, card_filter_lt_mem_profile d hd s] at h2
    have hsub : E.filter (fun e => ¬ d s < e) ⊆ (range (d s)).filter fun x => ∀ t, x ≠ d t := by
      intro x hx
      rw [mem_filter] at hx
      rw [mem_filter, mem_range]
      exact ⟨lt_of_le_of_ne (not_lt.mp hx.2) (hav x hx.1 s), hav x hx.1⟩
    have hle := card_le_card hsub
    by_cases hbig : ∃ e ∈ E, d s < e
    · obtain ⟨e, he, hlt⟩ := hbig
      have hsup : (range (d s)).filter (fun x => ∀ t, x ≠ d t) ⊆ E.filter (fun e => ¬ d s < e) := by
        intro x hx
        rw [mem_filter, mem_range] at hx
        rw [mem_filter]
        exact ⟨hinit e he x (lt_trans hx.1 hlt) hx.2, not_lt.mpr (le_of_lt hx.1)⟩
      have hge := card_le_card hsup
      omega
    · push_neg at hbig
      have hzero : (E.filter fun e => d s < e).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro x hx
        exact not_lt.mpr (hbig x hx)
      omega
  have hsum : ∑ s : Fin r, (E.filter fun e => d s < e).card = jetMult d E.card := by
    unfold jetMult
    exact sum_congr rfl fun s _ => hper s
  rw [hsplit, sum_congr rfl hgap, hcomm, hsum]
  omega

/-- For every `N` there is a set of the first `N` elements of `ℕ \ D`. -/
theorem exists_initialAvoiding {r : ℕ} (d : Fin r → ℕ) (N : ℕ) :
    ∃ E : Finset ℕ, E.card = N ∧ IsInitialAvoiding d E := by
  classical
  induction N with
  | zero => exact ⟨∅, card_empty, by simp [IsInitialAvoiding]⟩
  | succ n ih =>
    obtain ⟨E, hcard, hav, hinit⟩ := ih
    have hex : ∃ x, (∀ t, x ≠ d t) ∧ x ∉ E := by
      refine ⟨∑ e ∈ E, e + ∑ t : Fin r, d t + 1, ?_, ?_⟩
      · intro t h
        have := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ t)
        omega
      · intro h
        have := single_le_sum (f := fun e : ℕ => e) (fun _ _ => Nat.zero_le _) h
        omega
    let x := Nat.find hex
    have hx : (∀ t, x ≠ d t) ∧ x ∉ E := Nat.find_spec hex
    have hmin : ∀ y < x, ¬ ((∀ t, y ≠ d t) ∧ y ∉ E) := fun y hy => Nat.find_min hex hy
    refine ⟨insert x E, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hx.2, hcard]
    · intro e he
      rw [mem_insert] at he
      rcases he with rfl | he
      · exact hx.1
      · exact hav e he
    · intro e he y hy hyd
      rw [mem_insert] at he
      rw [mem_insert]
      rcases he with rfl | he
      · right
        by_contra hyE
        exact hmin y hy ⟨hyd, hyE⟩
      · exact Or.inr (hinit e he y hy hyd)

/-- Sharpness of B3a: `m_N` is attained by the first `N` elements of `ℕ \ D`. -/
theorem jetMult_sharp {r : ℕ} (d : Fin r → ℕ) (hd : StrictMono d) (N : ℕ) :
    ∃ E : Finset ℕ, E.card = N ∧ (∀ e ∈ E, ∀ s, e ≠ d s) ∧
      jetMult d N + ∑ i ∈ range N, i = ∑ e ∈ E, e := by
  obtain ⟨E, hcard, hE⟩ := exists_initialAvoiding d N
  refine ⟨E, hcard, hE.1, ?_⟩
  rw [← hcard]
  exact sum_eq_jetMult_of_initial d hd E hE

end Frames
