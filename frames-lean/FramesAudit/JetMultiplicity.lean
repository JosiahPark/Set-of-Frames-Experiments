import FramesAudit.JetCount
import FramesAudit.WronskianNonzero

/-!
# E4. Lemma 3.1 (common-jet multiplicity), analytic part

Roadmap item E4. Lemma 3.1 of the paper: if `N` linearly independent functions, analytic near `ζ`,
satisfy `r` differential relations at `ζ` with distinct highest orders `d₁ < ⋯ < d_r` and nonzero
highest coefficients, then their Wronskian vanishes at `ζ` to order at least
`m_N = ∑_s (N + s − d_s)₊` (`jetMult d N`).

Proved here, for entire functions `f₀, …, f_{N−1}`:

* `VanishesTo`: analytic at `ζ` with `analyticOrderAt ≥ n`; it is closed under sums, products and
  constant multiples (`VanishesTo.sum`, `VanishesTo.prod`, `VanishesTo.const_mul`), and the `i`-th
  derivative of a function vanishing to order `e` vanishes to order `e − i`
  (`vanishesTo_iteratedDeriv`).
* `wronskian_vanishesTo`: if `g_l` vanishes to order `e_l` at `ζ`, then `Wr(g)` vanishes to order
  `∑ e_l − N(N−1)/2` (expand the determinant over permutations).
* `wronskian_comb`: `Wr(∑_j B_{j0} f_j, …) = Wr(f) · det B` (column operations).
* The rank-increase filtration `W_k = {c : (∑ c_j f_j)^{(i)}(ζ) = 0 for i < k}` (`jetSub`):
  each step lowers the dimension by at most one (`finrank_le_card_jumps`), it reaches `0` when the
  jets are independent (`exists_jetSub_eq_bot`), and no jump happens at a highest order `d_s` of a
  relation (`not_jump_of_relation`).
* `lemma31_jets`: if no nonzero combination `∑ c_j f_j` has all derivatives zero at `ζ`, and the
  relations hold, then `Wr(f)^{(k)}(ζ) = 0` for every `k < m_N`. Proof as in the paper: pick
  vectors `c^{(l)}` at `N` jump indices `e_l` (they avoid every `d_s`), so `g_l = ∑_j c^{(l)}_j f_j`
  vanishes to order `e_l`, `det B ≠ 0` (leading-term argument), and B3
  (`jetMult_le_sum_sub`) gives `∑ e_l − N(N−1)/2 ≥ m_N`.
* `wronskian_eventually_zero_of_jet_zero`: if the jets are dependent (some nonzero `∑ c_j f_j` has all
  derivatives zero at `ζ`), the Wronskian vanishes near `ζ`.
* `lemma31_order` (E4c): `analyticOrderAt (wronskian f) ζ ≥ m_N` under the relations alone, with no
  independence hypothesis; `lemma31`: the same as `Wr(f)^{(k)}(ζ) = 0` for `k < m_N`.

Deviations from the paper: the functions are entire rather than analytic near `ζ` (the case used for
Theorem D, where they are Gaussian translates), and linear independence is not needed. The roadmap
planned E4a in `WronskianOrder.lean` and E4b in `JetRank.lean`; both are here instead. For E4b the
file uses the jump indices of the filtration `W_k` rather than a column echelon form, and shows at
least `N` of them when the jets are independent.

What this file does NOT prove: the zero count of Lemma 3.2 (E6), or any frame statement.
-/

namespace Frames

open Filter Topology Matrix Finset Module

/-! ### Vanishing order -/

/-- `F` is analytic at `ζ` and vanishes there to order at least `n`. -/
structure VanishesTo (F : ℂ → ℂ) (ζ : ℂ) (n : ℕ) : Prop where
  analytic : AnalyticAt ℂ F ζ
  order : (n : ℕ∞) ≤ analyticOrderAt F ζ

theorem VanishesTo.mono {F : ℂ → ℂ} {ζ : ℂ} {n m : ℕ} (h : VanishesTo F ζ n) (hm : m ≤ n) :
    VanishesTo F ζ m :=
  ⟨h.analytic, le_trans (by exact_mod_cast hm) h.order⟩

theorem VanishesTo.mul {F G : ℂ → ℂ} {ζ : ℂ} {n m : ℕ} (hF : VanishesTo F ζ n)
    (hG : VanishesTo G ζ m) : VanishesTo (fun z => F z * G z) ζ (n + m) := by
  refine ⟨by exact hF.analytic.mul hG.analytic, ?_⟩
  change ((n + m : ℕ) : ℕ∞) ≤ analyticOrderAt (F * G) ζ
  rw [analyticOrderAt_mul hF.analytic hG.analytic, Nat.cast_add]
  exact add_le_add hF.order hG.order

theorem VanishesTo.add {F G : ℂ → ℂ} {ζ : ℂ} {n : ℕ} (hF : VanishesTo F ζ n)
    (hG : VanishesTo G ζ n) : VanishesTo (fun z => F z + G z) ζ n := by
  refine ⟨by exact hF.analytic.add hG.analytic, ?_⟩
  change (n : ℕ∞) ≤ analyticOrderAt (F + G) ζ
  exact le_trans (le_min hF.order hG.order) le_analyticOrderAt_add

theorem vanishesTo_const (c : ℂ) (ζ : ℂ) : VanishesTo (fun _ => c) ζ 0 :=
  ⟨analyticAt_const, by simp⟩

theorem vanishesTo_zero (ζ : ℂ) (n : ℕ) : VanishesTo (fun _ => (0 : ℂ)) ζ n := by
  refine ⟨analyticAt_const, ?_⟩
  rw [analyticOrderAt_eq_top.mpr (Eventually.of_forall fun _ => rfl)]
  exact le_top

theorem VanishesTo.const_mul {F : ℂ → ℂ} {ζ : ℂ} {n : ℕ} (c : ℂ) (hF : VanishesTo F ζ n) :
    VanishesTo (fun z => c * F z) ζ n := by
  simpa using (vanishesTo_const c ζ).mul hF

theorem VanishesTo.sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {ζ : ℂ} {n : ℕ}
    (h : ∀ i ∈ s, VanishesTo (F i) ζ n) : VanishesTo (fun z => ∑ i ∈ s, F i z) ζ n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact vanishesTo_zero ζ n
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem VanishesTo.prod {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {ζ : ℂ} {n : ι → ℕ}
    (h : ∀ i ∈ s, VanishesTo (F i) ζ (n i)) :
    VanishesTo (fun z => ∏ i ∈ s, F i z) ζ (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact vanishesTo_const 1 ζ
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

theorem iteratedDeriv_iteratedDeriv_eq (k i : ℕ) (g : ℂ → ℂ) :
    iteratedDeriv k (iteratedDeriv i g) = iteratedDeriv (k + i) g := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    Function.iterate_add_apply]

theorem vanishesTo_iteratedDeriv {g : ℂ → ℂ} (hg : Differentiable ℂ g) {ζ : ℂ} {e : ℕ}
    (he : ∀ k < e, iteratedDeriv k g ζ = 0) (i : ℕ) :
    VanishesTo (iteratedDeriv i g) ζ (e - i) := by
  have hd : Differentiable ℂ (iteratedDeriv i g) :=
    ContDiff.differentiable_iteratedDeriv' i hg.contDiff
  refine ⟨hd.analyticAt ζ, ?_⟩
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hd.analyticAt ζ)]
  intro k hk
  rw [iteratedDeriv_iteratedDeriv_eq]
  exact he _ (by omega)

/-- If `g_l` has all derivatives of order `< e_l` zero at `ζ`, then `Wr(g)` vanishes at `ζ` to order
`∑ e_l − (0 + 1 + ⋯ + (N − 1))`. -/
theorem wronskian_vanishesTo {N : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, Differentiable ℂ (g j))
    (ζ : ℂ) (e : Fin N → ℕ) (he : ∀ j, ∀ k < e j, iteratedDeriv k (g j) ζ = 0) :
    VanishesTo (wronskian g) ζ (∑ j, e j - ∑ j : Fin N, (j : ℕ)) := by
  have hW : wronskian g = fun z => ∑ σ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, iteratedDeriv (σ i) (g i) z := by
    funext z
    rw [wronskian_def, Matrix.det_apply']
    simp only [Matrix.of_apply]
  rw [hW]
  refine VanishesTo.sum _ fun σ _ => ?_
  refine VanishesTo.const_mul _ ?_
  refine (VanishesTo.prod univ (n := fun i => e i - σ i) fun i _ =>
    vanishesTo_iteratedDeriv (hg i) (he i) (σ i)).mono ?_
  show ∑ j, e j - ∑ j : Fin N, (j : ℕ) ≤ ∑ i, (e i - (σ i : ℕ))
  have h1 : ∑ i, (σ i : ℕ) = ∑ i : Fin N, (i : ℕ) := Equiv.sum_comp σ (fun i => (i : ℕ))
  have h2 : ∑ i, e i ≤ ∑ i, (e i - (σ i : ℕ)) + ∑ i, (σ i : ℕ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by omega
  omega

/-- Column operations: `Wr(∑_j B_{j0} f_j, …, ∑_j B_{j,N−1} f_j) = Wr(f) · det B`. -/
theorem wronskian_comb {N : ℕ} (f : Fin N → ℂ → ℂ) (hf : ∀ j, Differentiable ℂ (f j))
    (B : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    wronskian (fun l w => ∑ j, B j l * f j w) z = wronskian f z * B.det := by
  rw [wronskian_def, wronskian_def, ← Matrix.det_mul]
  congr 1
  ext i l
  simp only [Matrix.of_apply, Matrix.mul_apply]
  have hcd : ∀ j ∈ (univ : Finset (Fin N)),
      ContDiffAt ℂ (i : ℕ) (fun w => B j l * f j w) z :=
    fun j _ => (contDiff_const.mul (hf j).contDiff).contDiffAt
  rw [iteratedDeriv_fun_sum hcd]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_const_mul_field, mul_comm]

theorem differentiable_comb {N : ℕ} {f : Fin N → ℂ → ℂ} (hf : ∀ j, Differentiable ℂ (f j))
    (b : Fin N → ℂ) : Differentiable ℂ (fun w => ∑ j, b j * f j w) := by
  have h := Differentiable.sum (u := univ) fun j _ => (differentiable_const (b j)).mul (hf j)
  convert h using 1
  funext w
  simp [Finset.sum_apply]

theorem iteratedDeriv_comb {N : ℕ} {f : Fin N → ℂ → ℂ} (hf : ∀ j, Differentiable ℂ (f j))
    (b : Fin N → ℂ) (k : ℕ) (ζ : ℂ) :
    iteratedDeriv k (fun w => ∑ j, b j * f j w) ζ = ∑ j, b j * iteratedDeriv k (f j) ζ := by
  have hcd : ∀ j ∈ (univ : Finset (Fin N)), ContDiffAt ℂ (k : ℕ) (fun w => b j * f j w) ζ :=
    fun j _ => (contDiff_const.mul (hf j).contDiff).contDiffAt
  rw [iteratedDeriv_fun_sum hcd]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_const_mul_field]

/-! ### The rank-increase filtration -/

section Jets

variable {N : ℕ} (f : Fin N → ℂ → ℂ) (ζ : ℂ)

/-- `c ↦ (∑_j c_j f_j)^{(k)}(ζ)`. -/
noncomputable def jetL (k : ℕ) : (Fin N → ℂ) →ₗ[ℂ] ℂ where
  toFun c := ∑ j, c j * iteratedDeriv k (f j) ζ
  map_add' c c' := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.mul_sum, mul_assoc]

theorem jetL_apply (k : ℕ) (c : Fin N → ℂ) :
    jetL f ζ k c = ∑ j, c j * iteratedDeriv k (f j) ζ := rfl

/-- `W_k = {c : (∑ c_j f_j)^{(i)}(ζ) = 0 for all i < k}`. -/
noncomputable def jetSub : ℕ → Submodule ℂ (Fin N → ℂ)
  | 0 => ⊤
  | k + 1 => jetSub k ⊓ LinearMap.ker (jetL f ζ k)

theorem jetSub_zero : jetSub f ζ 0 = ⊤ := rfl

theorem jetSub_succ (k : ℕ) :
    jetSub f ζ (k + 1) = jetSub f ζ k ⊓ LinearMap.ker (jetL f ζ k) := rfl

theorem mem_jetSub {k : ℕ} {c : Fin N → ℂ} : c ∈ jetSub f ζ k ↔ ∀ i < k, jetL f ζ i c = 0 := by
  induction k with
  | zero => simp [jetSub_zero]
  | succ k ih =>
    rw [jetSub_succ, Submodule.mem_inf, LinearMap.mem_ker, ih]
    constructor
    · rintro ⟨h, hk⟩ i hi
      by_cases hik : i < k
      · exact h i hik
      · have : i = k := by omega
        subst this
        exact hk
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

theorem jetSub_anti : Antitone (jetSub f ζ) :=
  antitone_nat_of_succ_le fun k => by
    rw [jetSub_succ]
    exact inf_le_left

/-- `k` is a rank-increase index: some `c ∈ W_k` has nonzero `k`-th jet. -/
def IsJump (k : ℕ) : Prop := ∃ c ∈ jetSub f ζ k, jetL f ζ k c ≠ 0

theorem jetSub_succ_of_not_jump {k : ℕ} (h : ¬ IsJump f ζ k) :
    jetSub f ζ (k + 1) = jetSub f ζ k := by
  rw [jetSub_succ]
  refine inf_eq_left.mpr fun c hc => ?_
  exact LinearMap.mem_ker.mpr (by
    by_contra h'
    exact h ⟨c, hc, h'⟩)

theorem finrank_le_finrank_inf_ker_add_one (U : Submodule ℂ (Fin N → ℂ))
    (φ : (Fin N → ℂ) →ₗ[ℂ] ℂ) :
    finrank ℂ U ≤ finrank ℂ ↥(U ⊓ LinearMap.ker φ) + 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict U)
  have h1 : finrank ℂ (LinearMap.range (φ.domRestrict U)) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range (φ.domRestrict U))
  have h2 : finrank ℂ (LinearMap.ker (φ.domRestrict U)) ≤ finrank ℂ ↥(U ⊓ LinearMap.ker φ) := by
    rw [(Submodule.equivMapOfInjective U.subtype U.injective_subtype _).finrank_eq]
    apply Submodule.finrank_mono
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    refine Submodule.mem_inf.mpr ⟨y.2, ?_⟩
    simpa [LinearMap.mem_ker] using hy
  omega

open Classical in
theorem finrank_le_card_jumps (K : ℕ) :
    finrank ℂ (jetSub f ζ 0) ≤
      finrank ℂ (jetSub f ζ K) + ((range K).filter (IsJump f ζ)).card := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [range_add_one, filter_insert]
    by_cases hj : IsJump f ζ K
    · rw [if_pos hj, card_insert_of_notMem (by simp)]
      have := finrank_le_finrank_inf_ker_add_one (jetSub f ζ K) (jetL f ζ K)
      rw [← jetSub_succ] at this
      omega
    · rw [if_neg hj, jetSub_succ_of_not_jump f ζ hj]
      exact ih

theorem exists_jetSub_eq_bot (hind : ∀ c, (∀ k, jetL f ζ k c = 0) → c = 0) :
    ∃ K, jetSub f ζ K = ⊥ := by
  suffices h : ∀ n k, finrank ℂ (jetSub f ζ k) ≤ n → ∃ K, jetSub f ζ K = ⊥ from
    h _ 0 le_rfl
  intro n
  induction n with
  | zero =>
    intro k hk
    exact ⟨k, Submodule.finrank_eq_zero.mp (by omega)⟩
  | succ n ih =>
    intro k hk
    by_cases hb : jetSub f ζ k = ⊥
    · exact ⟨k, hb⟩
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    have hex : ∃ i, jetL f ζ i c ≠ 0 := by
      by_contra h
      exact hc0 (hind c fun k => by
        by_contra h'
        exact h ⟨k, h'⟩)
    obtain ⟨i, hi⟩ := hex
    have hik : k ≤ i := by
      by_contra h
      exact hi ((mem_jetSub f ζ).mp hc i (by omega))
    have hlt : jetSub f ζ (i + 1) < jetSub f ζ k := by
      refine lt_of_le_of_ne (jetSub_anti f ζ (by omega)) fun heq => ?_
      have hc' : c ∈ jetSub f ζ (i + 1) := by
        rw [heq]
        exact hc
      exact hi ((mem_jetSub f ζ).mp hc' i (by omega))
    have := Submodule.finrank_lt_finrank_of_lt hlt
    exact ih (i + 1) (by omega)

/-- A relation `∑_{k ≤ m} a_k f_j^{(k)}(ζ) = 0` (all `j`) with `a_m ≠ 0` rules out a jump at `m`. -/
theorem not_jump_of_relation {m : ℕ} (a : ℕ → ℂ) (ha : a m ≠ 0)
    (hrel : ∀ j, ∑ k ∈ range (m + 1), a k * iteratedDeriv k (f j) ζ = 0) :
    ¬ IsJump f ζ m := by
  rintro ⟨c, hc, hne⟩
  have hc' := (mem_jetSub f ζ).mp hc
  apply hne
  have hsum : ∑ k ∈ range (m + 1), a k * jetL f ζ k c = 0 := by
    simp only [jetL_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    calc ∑ k ∈ range (m + 1), a k * (c j * iteratedDeriv k (f j) ζ)
        = c j * ∑ k ∈ range (m + 1), a k * iteratedDeriv k (f j) ζ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [hrel j, mul_zero]
  rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk => by
    rw [hc' k (Finset.mem_range.mp hk), mul_zero]), zero_add] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left ha

end Jets

/-! ### Lemma 3.1 -/

open Classical in
/-- **Lemma 3.1** (analytic part), jet form. Entire `f₀, …, f_{N−1}` with independent jets at `ζ`
(no nonzero combination has all derivatives zero at `ζ`), satisfying `r` relations at `ζ` with
highest orders `d₀ < ⋯ < d_{r−1}` and nonzero highest coefficients: then
`Wr(f)^{(k)}(ζ) = 0` for all `k < m_N`. -/
theorem lemma31_jets {N r : ℕ} (f : Fin N → ℂ → ℂ) (hf : ∀ j, Differentiable ℂ (f j)) (ζ : ℂ)
    (hind : ∀ c : Fin N → ℂ, (∀ k, ∑ j, c j * iteratedDeriv k (f j) ζ = 0) → c = 0)
    (d : Fin r → ℕ) (hd : StrictMono d)
    (hrel : ∀ s, ∃ a : ℕ → ℂ, a (d s) ≠ 0 ∧
      ∀ j, ∑ k ∈ range (d s + 1), a k * iteratedDeriv k (f j) ζ = 0) :
    ∀ k < jetMult d N, iteratedDeriv k (wronskian f) ζ = 0 := by
  -- the filtration reaches `0`, so there are at least `N` jumps
  obtain ⟨K, hK⟩ := exists_jetSub_eq_bot f ζ hind
  have hcard : N ≤ ((range K).filter (IsJump f ζ)).card := by
    have := finrank_le_card_jumps f ζ K
    rw [hK, finrank_bot, jetSub_zero, finrank_top, Module.finrank_fin_fun] at this
    omega
  obtain ⟨E, hEJ, hEcard⟩ := Finset.exists_subset_card_eq hcard
  have hEjump : ∀ x ∈ E, IsJump f ζ x := fun x hx => (Finset.mem_filter.mp (hEJ hx)).2
  have hEavoid : ∀ x ∈ E, ∀ s, x ≠ d s := by
    intro x hx s hxs
    obtain ⟨a, ha, hra⟩ := hrel s
    exact not_jump_of_relation f ζ a ha hra (hxs ▸ hEjump x hx)
  -- a vector at each jump
  have hc : ∀ x, ∃ c : Fin N → ℂ, IsJump f ζ x → c ∈ jetSub f ζ x ∧ jetL f ζ x c ≠ 0 := by
    intro x
    by_cases hx : IsJump f ζ x
    · obtain ⟨c, h1, h2⟩ := hx
      exact ⟨c, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose c hc using hc
  set e := E.orderEmbOfFin hEcard
  have he_mem : ∀ l, e l ∈ E := fun l => E.orderEmbOfFin_mem hEcard l
  have hcj : ∀ l, c (e l) ∈ jetSub f ζ (e l) ∧ jetL f ζ (e l) (c (e l)) ≠ 0 :=
    fun l => hc _ (hEjump _ (he_mem l))
  have hsumE : ∑ x ∈ E, x = ∑ l, e l := by
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ E hEcard]
    rw [Finset.sum_image fun a _ b _ h => e.injective h]
  obtain ⟨B, hBdef⟩ : ∃ B : Matrix (Fin N) (Fin N) ℂ, B = Matrix.of fun j l => c (e l) j :=
    ⟨_, rfl⟩
  -- `det B ≠ 0`: leading-term argument
  have hB : B.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hS : (univ.filter fun l => v l ≠ 0).Nonempty := by
      by_contra hne
      apply hv0
      funext l
      by_contra hl
      exact hne ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩⟩
    set l₀ := (univ.filter fun l => v l ≠ 0).min' hS
    have hl₀ : v l₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
    have hbelow : ∀ l < l₀, v l = 0 := by
      intro l hl
      by_contra hvl
      exact absurd (Finset.min'_le _ l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hvl⟩))
        (not_le.mpr hl)
    have hBv : B *ᵥ v = ∑ l, v l • c (e l) := by
      funext j
      simp only [hBdef, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hsum : jetL f ζ (e l₀) (B *ᵥ v) = 0 := by rw [hv, map_zero]
    rw [hBv, map_sum, Finset.sum_eq_single l₀] at hsum
    · rw [map_smul, smul_eq_mul] at hsum
      exact mul_ne_zero hl₀ (hcj l₀).2 hsum
    · intro l _ hl
      rcases hl.lt_or_gt with hl | hl
      · rw [hbelow l hl, zero_smul, map_zero]
      · rw [map_smul, smul_eq_mul]
        have hlt : e l₀ < e l := e.strictMono hl
        rw [(mem_jetSub f ζ).mp (hcj l).1 (e l₀) hlt, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ l₀) h
  -- the combined functions `g_l` vanish to order `e_l`
  obtain ⟨g, hgdef⟩ : ∃ g : Fin N → ℂ → ℂ, g = fun l w => ∑ j, B j l * f j w := ⟨_, rfl⟩
  have hg : ∀ l, Differentiable ℂ (g l) := fun l => by
    rw [hgdef]
    exact differentiable_comb hf (fun j => B j l)
  have he : ∀ l, ∀ k < e l, iteratedDeriv k (g l) ζ = 0 := by
    intro l k hk
    simp only [hgdef]
    rw [iteratedDeriv_comb hf (fun j => B j l) k ζ]
    have := (mem_jetSub f ζ).mp (hcj l).1 k hk
    rw [jetL_apply] at this
    simpa [hBdef] using this
  have hWg := wronskian_vanishesTo g hg ζ e he
  have hWfg : wronskian f = fun z => wronskian g z * B.det⁻¹ := by
    funext z
    rw [hgdef, wronskian_comb f hf B z, mul_assoc, mul_inv_cancel₀ hB, mul_one]
  -- B3 finishes
  intro k hk
  have h1 := jetMult_le_sum_sub d hd E hEavoid
  have hr : ∑ i ∈ range N, i = ∑ l : Fin N, (l : ℕ) :=
    (Fin.sum_univ_eq_sum_range (fun i => i) N).symm
  rw [hEcard, hsumE, hr] at h1
  have hk' : k < ∑ l, e l - ∑ l : Fin N, (l : ℕ) := by omega
  rw [hWfg, iteratedDeriv_mul_const_field,
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hWg.analytic).mp hWg.order k hk',
    zero_mul]

/-- An entire function with all derivatives zero at `ζ` vanishes near `ζ`. -/
theorem eventually_zero_of_iteratedDeriv_eq_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F) {ζ : ℂ}
    (h : ∀ k, iteratedDeriv k F ζ = 0) : ∀ᶠ z in 𝓝 ζ, F z = 0 := by
  refine analyticOrderAt_eq_top.mp ?_
  by_contra hne
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
  have := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hF.analyticAt ζ)
    (n := n + 1)).mpr fun i _ => h i
  rw [← hn] at this
  have h' : n + 1 ≤ n := by exact_mod_cast this
  omega

/-- Degenerate case: if a nonzero combination `∑ c_j f_j` has all derivatives zero at `ζ`, then the
Wronskian vanishes near `ζ` (its columns are dependent there). -/
theorem wronskian_eventually_zero_of_jet_zero {N : ℕ} (f : Fin N → ℂ → ℂ)
    (hf : ∀ j, Differentiable ℂ (f j)) (ζ : ℂ) (c : Fin N → ℂ) (hc0 : c ≠ 0)
    (hc : ∀ k, ∑ j, c j * iteratedDeriv k (f j) ζ = 0) : wronskian f =ᶠ[𝓝 ζ] 0 := by
  obtain ⟨F, hFdef⟩ : ∃ F : ℂ → ℂ, F = fun w => ∑ j, c j * f j w := ⟨_, rfl⟩
  have hF : Differentiable ℂ F := by
    rw [hFdef]
    exact differentiable_comb hf c
  have hev : ∀ᶠ z in 𝓝 ζ, F z = 0 := eventually_zero_of_iteratedDeriv_eq_zero hF fun k => by
    rw [hFdef, iteratedDeriv_comb hf c k ζ]
    exact hc k
  filter_upwards [hev.eventually_nhds] with z hz
  have hz' : F =ᶠ[𝓝 z] 0 := hz
  rw [Pi.zero_apply, wronskian_def]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc0, ?_⟩
  funext i
  have h1 := hz'.iteratedDeriv_eq (i : ℕ)
  rw [hFdef, iteratedDeriv_comb hf c (i : ℕ) z, iteratedDeriv_const_zero] at h1
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h1

/-- **Lemma 3.1** (analytic part), roadmap E4c. Entire `f₀, …, f_{N−1}` satisfying `r` relations at
`ζ` with highest orders `d₀ < ⋯ < d_{r−1}` and nonzero highest coefficients: the Wronskian vanishes
at `ζ` to order at least `m_N`. No linear independence is assumed: when the jets at `ζ` are
dependent the Wronskian vanishes near `ζ`. -/
theorem lemma31_order {N r : ℕ} (f : Fin N → ℂ → ℂ) (hf : ∀ j, Differentiable ℂ (f j)) (ζ : ℂ)
    (d : Fin r → ℕ) (hd : StrictMono d)
    (hrel : ∀ s, ∃ a : ℕ → ℂ, a (d s) ≠ 0 ∧
      ∀ j, ∑ k ∈ range (d s + 1), a k * iteratedDeriv k (f j) ζ = 0) :
    (jetMult d N : ℕ∞) ≤ analyticOrderAt (wronskian f) ζ := by
  have hWa : AnalyticAt ℂ (wronskian f) ζ :=
    (wronskian_vanishesTo f hf ζ (fun _ => 0) fun _ _ hk => absurd hk (Nat.not_lt_zero _)).analytic
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hWa]
  by_cases hind : ∀ c : Fin N → ℂ, (∀ k, ∑ j, c j * iteratedDeriv k (f j) ζ = 0) → c = 0
  · exact lemma31_jets f hf ζ hind d hd hrel
  · obtain ⟨c, hc⟩ := not_forall.mp hind
    obtain ⟨hcj, hc0⟩ := not_imp.mp hc
    have hW := wronskian_eventually_zero_of_jet_zero f hf ζ c hc0 hcj
    intro k _
    rw [hW.iteratedDeriv_eq k, iteratedDeriv_const_zero]

/-- **Lemma 3.1** (analytic part) for `N` linearly independent entire functions, in the paper's
form: `Wr(f)^{(k)}(ζ) = 0` for every `k < m_N`. -/
theorem lemma31 {N r : ℕ} (f : Fin N → ℂ → ℂ) (hf : ∀ j, Differentiable ℂ (f j))
    (ζ : ℂ) (d : Fin r → ℕ) (hd : StrictMono d)
    (hrel : ∀ s, ∃ a : ℕ → ℂ, a (d s) ≠ 0 ∧
      ∀ j, ∑ k ∈ range (d s + 1), a k * iteratedDeriv k (f j) ζ = 0) :
    ∀ k < jetMult d N, iteratedDeriv k (wronskian f) ζ = 0 := by
  have hWa : AnalyticAt ℂ (wronskian f) ζ :=
    (wronskian_vanishesTo f hf ζ (fun _ => 0) fun _ _ hk => absurd hk (Nat.not_lt_zero _)).analytic
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hWa).mp (lemma31_order f hf ζ d hd hrel)

end Frames
