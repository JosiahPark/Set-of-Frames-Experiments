import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import FramesAudit.GaussSum

/-!
# H2. The interval certificate of §7

Roadmap item H2. §7 of the paper takes `α = 3/5`, `β = 5π/3`, the sums
`S_d(u) = ∑_ℓ (−1)^ℓ (u − 3ℓ)^d e^{−β(u−3ℓ)²}`, the matrices `B_0`, `B_2`, `T = B_0⁻¹ B_2`, and
`λ_± = (tr T ± √((tr T)² − 4 det T)) / (2α)`.

Proved here, in the kernel, with exact rational arithmetic:

* `s7Sum_tail`: the terms with `|ℓ| ≥ 2` contribute at most `10⁻³⁰`.
* `det_s7B0_pos`: `det B_0 > 0`.
* `s7_disc_pos`: the discriminant is positive.
* `s7LambdaMinus_mem`, `s7LambdaPlus_mem`: the two brackets of width `10⁻¹⁵` stated in the paper.
* `s7_det_eq_zero`: `det(B_2 − αλ_± B_0) = 0`.

The method: every weight is a power of `w = e^{−π/60}`, since `β (m/10)² = π m²/60`. `w` is
enclosed with twenty digits of `π` and the Taylor series, and its powers by repeated products.

What this file does NOT prove: that `g_±` fails to generate a frame (see `Section7.lean`).
-/

namespace Frames

noncomputable def w : ℝ := Real.exp (-(Real.pi / 60))

theorem near_mul {x y x0 y0 z0 ex ey ez : ℝ} (hx : |x - x0| ≤ ex) (hy : |y - y0| ≤ ey)
    (h : |x0 * y0 - z0| + |x0| * ey + |y0| * ex + ex * ey ≤ ez) : |x * y - z0| ≤ ez := by
  have e : x * y - z0 = (x0 * y0 - z0) + x0 * (y - y0) + y0 * (x - x0) + (x - x0) * (y - y0) := by
    ring
  have hex : 0 ≤ ex := (abs_nonneg _).trans hx
  have h1 : |x0 * (y - y0)| ≤ |x0| * ey := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  have h2 : |y0 * (x - x0)| ≤ |y0| * ex := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h3 : |(x - x0) * (y - y0)| ≤ ex * ey := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hex
  rw [e]
  refine le_trans ?_ h
  refine (abs_add_le _ _).trans (add_le_add ?_ h3)
  refine (abs_add_le _ _).trans (add_le_add ?_ h2)
  exact (abs_add_le _ _).trans (add_le_add le_rfl h1)

theorem near_sub_mul {x y x0 y0 z z0 ex ey ez : ℝ} (hx : |x - x0| ≤ ex) (hy : |y - y0| ≤ ey)
    (h : |x0 - z * y0 - z0| + ex + |z| * ey ≤ ez) : |x - z * y - z0| ≤ ez := by
  have e : x - z * y - z0 = (x0 - z * y0 - z0) + (x - x0) - z * (y - y0) := by ring
  have h1 : |z * (y - y0)| ≤ |z| * ey := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  rw [e]
  refine le_trans ?_ h
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl hx)) h1)

theorem near_w1 : |w ^ 1 - (948987286154113034846871344003 / 1000000000000000000000000000000 : ℝ)| ≤ (1 / 1000000000000000000000 : ℝ) := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  have key : ∀ x : ℝ, |x| ≤ 1 → |Real.exp x - ∑ m ∈ Finset.range 16, x ^ m / m.factorial|
      ≤ |x| ^ 16 * ((16 : ℕ).succ / ((16 : ℕ).factorial * (16 : ℕ))) := fun x hx =>
    Real.exp_bound hx (by norm_num)
  have h1 := abs_le.mp (key (-(3.14159265358979323846 / 60)) (by rw [abs_le]; norm_num))
  have h2 := abs_le.mp (key (-(3.14159265358979323847 / 60)) (by rw [abs_le]; norm_num))
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg] at h1 h2
  have m1 : w ≤ Real.exp (-(3.14159265358979323846 / 60)) :=
    Real.exp_le_exp.mpr (by linarith)
  have m2 : Real.exp (-(3.14159265358979323847 / 60)) ≤ w :=
    Real.exp_le_exp.mpr (by linarith)
  norm_num at m1 m2
  rw [pow_one, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem near_w2 : |w ^ 2 - (900576869282148417376862552183 / 1000000000000000000000000000000 : ℝ)| ≤ (19 / 10000000000000000000000 : ℝ) := by
  rw [show w ^ 2 = w ^ 1 * w ^ 1 by rw [← pow_add]]
  exact near_mul near_w1 near_w1 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w4 : |w ^ 4 - (162207739497207167541745574001 / 200000000000000000000000000000 : ℝ)| ≤ (7 / 2000000000000000000000 : ℝ) := by
  rw [show w ^ 4 = w ^ 2 * w ^ 2 by rw [← pow_add]]
  exact near_mul near_w2 near_w2 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w8 : |w ^ 8 - (65778376881984555425741106997 / 100000000000000000000000000000 : ℝ)| ≤ (57 / 10000000000000000000000 : ℝ) := by
  rw [show w ^ 8 = w ^ 4 * w ^ 4 by rw [← pow_add]]
  exact near_mul near_w4 near_w4 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w16 : |w ^ 16 - (86535897304568004077424664779 / 200000000000000000000000000000 : ℝ)| ≤ (3 / 400000000000000000000 : ℝ) := by
  rw [show w ^ 16 = w ^ 8 * w ^ 8 by rw [← pow_add]]
  exact near_mul near_w8 near_w8 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w32 : |w ^ 32 - (187211538057668498836021768521 / 1000000000000000000000000000000 : ℝ)| ≤ (13 / 2000000000000000000000 : ℝ) := by
  rw [show w ^ 32 = w ^ 16 * w ^ 16 by rw [← pow_add]]
  exact near_mul near_w16 near_w16 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w64 : |w ^ 64 - (35048159981917860725811345931 / 1000000000000000000000000000000 : ℝ)| ≤ (1 / 400000000000000000000 : ℝ) := by
  rw [show w ^ 64 = w ^ 32 * w ^ 32 by rw [← pow_add]]
  exact near_mul near_w32 near_w32 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w128 : |w ^ 128 - (1965397628988973727166189 / 1600000000000000000000000000 : ℝ)| ≤ (9 / 50000000000000000000000 : ℝ) := by
  rw [show w ^ 128 = w ^ 64 * w ^ 64 by rw [← pow_add]]
  exact near_mul near_w64 near_w64 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w256 : |w ^ 256 - (1508901500013859226574829 / 1000000000000000000000000000000 : ℝ)| ≤ (9 / 20000000000000000000000000 : ℝ) := by
  rw [show w ^ 256 = w ^ 128 * w ^ 128 by rw [← pow_add]]
  exact near_mul near_w128 near_w128 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w512 : |w ^ 512 - (142298983546504651 / 62500000000000000000000000000 : ℝ)| ≤ (19 / 10000000000000000000000000000000 : ℝ) := by
  rw [show w ^ 512 = w ^ 256 * w ^ 256 by rw [← pow_add]]
  exact near_mul near_w256 near_w256 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w1024 : |w ^ 1024 - (20249 / 3906250000000000000000000000 : ℝ)| ≤ (19 / 100000000000000000000000000000000 : ℝ) := by
  rw [show w ^ 1024 = w ^ 512 * w ^ 512 by rw [← pow_add]]
  exact near_mul near_w512 near_w512 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w2048 : |w ^ 2048 - (0 : ℝ)| ≤ (27 / 1000000000000000000000000000000000000000000000000 : ℝ) := by
  rw [show w ^ 2048 = w ^ 1024 * w ^ 1024 by rw [← pow_add]]
  exact near_mul near_w1024 near_w1024 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w9 : |w ^ 9 - (624228433648569708359745498819 / 1000000000000000000000000000000 : ℝ)| ≤ (61 / 10000000000000000000000 : ℝ) := by
  rw [show w ^ 9 = w ^ 1 * w ^ 8 by rw [← pow_add]]
  exact near_mul near_w1 near_w8 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w17 : |w ^ 17 - (410607331689865076743381676603 / 1000000000000000000000000000000 : ℝ)| ≤ (19 / 2500000000000000000000 : ℝ) := by
  rw [show w ^ 17 = w ^ 1 * w ^ 16 by rw [← pow_add]]
  exact near_mul near_w1 near_w16 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w49 : |w ^ 49 - (76870430103414888459235503403 / 1000000000000000000000000000000 : ℝ)| ≤ (41 / 10000000000000000000000 : ℝ) := by
  rw [show w ^ 49 = w ^ 17 * w ^ 32 by rw [← pow_add]]
  exact near_mul near_w17 near_w32 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w81 : |w ^ 81 - (14391031450814802629495203107 / 1000000000000000000000000000000 : ℝ)| ≤ (13 / 10000000000000000000000 : ℝ) := by
  rw [show w ^ 81 = w ^ 17 * w ^ 64 by rw [← pow_add]]
  exact near_mul near_w17 near_w64 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w25 : |w ^ 25 - (135045419072009926511652415457 / 500000000000000000000000000000 : ℝ)| ≤ (37 / 5000000000000000000000 : ℝ) := by
  rw [show w ^ 25 = w ^ 9 * w ^ 16 by rw [← pow_add]]
  exact near_mul near_w9 near_w16 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w57 : |w ^ 57 - (50564121224226755372155400011 / 1000000000000000000000000000000 : ℝ)| ≤ (1 / 312500000000000000000 : ℝ) := by
  rw [show w ^ 57 = w ^ 25 * w ^ 32 by rw [← pow_add]]
  exact near_mul near_w25 near_w32 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w121 : |w ^ 121 - (221522426251473464538841913 / 125000000000000000000000000000 : ℝ)| ≤ (3 / 12500000000000000000000 : ℝ) := by
  rw [show w ^ 121 = w ^ 57 * w ^ 64 by rw [← pow_add]]
  exact near_mul near_w57 near_w64 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w41 : |w ^ 41 - (3651961411333687603172301441 / 31250000000000000000000000000 : ℝ)| ≤ (13 / 2500000000000000000000 : ℝ) := by
  rw [show w ^ 41 = w ^ 9 * w ^ 32 by rw [← pow_add]]
  exact near_mul near_w9 near_w32 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w169 : |w ^ 169 - (35887781494972279101008097 / 250000000000000000000000000000 : ℝ)| ≤ (7 / 250000000000000000000000 : ℝ) := by
  rw [show w ^ 169 = w ^ 41 * w ^ 128 by rw [← pow_add]]
  exact near_mul near_w41 near_w128 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w33 : |w ^ 33 - (35532273887616855697301660663 / 200000000000000000000000000000 : ℝ)| ≤ (1 / 156250000000000000000 : ℝ) := by
  rw [show w ^ 33 = w ^ 1 * w ^ 32 by rw [← pow_add]]
  exact near_mul near_w1 near_w32 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w289 : |w ^ 289 - (268073506839641774107347 / 1000000000000000000000000000000 : ℝ)| ≤ (9 / 100000000000000000000000000 : ℝ) := by
  rw [show w ^ 289 = w ^ 33 * w ^ 256 by rw [← pow_add]]
  exact near_mul near_w33 near_w256 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w105 : |w ^ 105 - (511978111168854486569204119 / 125000000000000000000000000000 : ℝ)| ≤ (3 / 6250000000000000000000 : ℝ) := by
  rw [show w ^ 105 = w ^ 41 * w ^ 64 by rw [← pow_add]]
  exact near_mul near_w41 near_w64 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w361 : |w ^ 361 - (77252453991694690871 / 12500000000000000000000000000 : ℝ)| ≤ (13 / 5000000000000000000000000000 : ℝ) := by
  rw [show w ^ 361 = w ^ 105 * w ^ 256 by rw [← pow_add]]
  exact near_mul near_w105 near_w256 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w185 : |w ^ 185 - (15527906869688485714152659 / 250000000000000000000000000000 : ℝ)| ≤ (7 / 500000000000000000000000 : ℝ) := by
  rw [show w ^ 185 = w ^ 57 * w ^ 128 by rw [← pow_add]]
  exact near_mul near_w57 near_w128 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w441 : |w ^ 441 - (749762622967950893 / 8000000000000000000000000000 : ℝ)| ≤ (1 / 20000000000000000000000000000 : ℝ) := by
  rw [show w ^ 441 = w ^ 185 * w ^ 256 by rw [← pow_add]]
  exact near_mul near_w185 near_w256 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w529 : |w ^ 529 - (934864094979364613 / 1000000000000000000000000000000 : ℝ)| ≤ (11 / 10000000000000000000000000000000 : ℝ) := by
  rw [show w ^ 529 = w ^ 17 * w ^ 512 by rw [← pow_add]]
  exact near_mul near_w17 near_w512 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w89 : |w ^ 89 - (4733093452460945349967379527 / 500000000000000000000000000000 : ℝ)| ≤ (47 / 50000000000000000000000 : ℝ) := by
  rw [show w ^ 89 = w ^ 25 * w ^ 64 by rw [← pow_add]]
  exact near_mul near_w25 near_w64 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w217 : |w ^ 217 - (1162801331156247228271213 / 100000000000000000000000000000 : ℝ)| ≤ (29 / 10000000000000000000000000 : ℝ) := by
  rw [show w ^ 217 = w ^ 89 * w ^ 128 by rw [← pow_add]]
  exact near_mul near_w89 near_w128 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w729 : |w ^ 729 - (26474471598409 / 1000000000000000000000000000000 : ℝ)| ≤ (9 / 200000000000000000000000000000000 : ℝ) := by
  rw [show w ^ 729 = w ^ 217 * w ^ 512 by rw [← pow_add]]
  exact near_mul near_w217 near_w512 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w73 : |w ^ 73 - (2187805800777706943360362913 / 100000000000000000000000000000 : ℝ)| ≤ (9 / 5000000000000000000000 : ℝ) := by
  rw [show w ^ 73 = w ^ 9 * w ^ 64 by rw [← pow_add]]
  exact near_mul near_w9 near_w64 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w329 : |w ^ 329 - (8252958636331261174229 / 250000000000000000000000000000 : ℝ)| ≤ (13 / 1000000000000000000000000000 : ℝ) := by
  rw [show w ^ 329 = w ^ 73 * w ^ 256 by rw [← pow_add]]
  exact near_mul near_w73 near_w256 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w841 : |w ^ 841 - (75160808013 / 1000000000000000000000000000000 : ℝ)| ≤ (3 / 25000000000000000000000000000000 : ℝ) := by
  rw [show w ^ 841 = w ^ 329 * w ^ 512 by rw [← pow_add]]
  exact near_mul near_w329 near_w512 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w65 : |w ^ 65 - (33260258225935418025725728327 / 1000000000000000000000000000000 : ℝ)| ≤ (1 / 400000000000000000000 : ℝ) := by
  rw [show w ^ 65 = w ^ 1 * w ^ 64 by rw [← pow_add]]
  exact near_mul near_w1 near_w64 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w193 : |w ^ 193 - (20428010205254525066613449 / 500000000000000000000000000000 : ℝ)| ≤ (91 / 10000000000000000000000000 : ℝ) := by
  rw [show w ^ 193 = w ^ 65 * w ^ 128 by rw [← pow_add]]
  exact near_mul near_w65 near_w128 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w449 : |w ^ 449 - (61647710482013954353 / 1000000000000000000000000000000 : ℝ)| ≤ (33 / 1000000000000000000000000000000 : ℝ) := by
  rw [show w ^ 449 = w ^ 193 * w ^ 256 by rw [← pow_add]]
  exact near_mul near_w193 near_w256 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w961 : |w ^ 961 - (28071701 / 200000000000000000000000000000 : ℝ)| ≤ (37 / 100000000000000000000000000000000 : ℝ) := by
  rw [show w ^ 961 = w ^ 449 * w ^ 512 by rw [← pow_add]]
  exact near_mul near_w449 near_w512 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w1089 : |w ^ 1089 - (172413 / 1000000000000000000000000000000 : ℝ)| ≤ (7 / 20000000000000000000000000000000 : ℝ) := by
  rw [show w ^ 1089 = w ^ 65 * w ^ 1024 by rw [← pow_add]]
  exact near_mul near_w65 near_w1024 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w345 : |w ^ 345 - (14283543620248192289083 / 1000000000000000000000000000000 : ℝ)| ≤ (57 / 10000000000000000000000000000 : ℝ) := by
  rw [show w ^ 345 = w ^ 89 * w ^ 256 by rw [← pow_add]]
  exact near_mul near_w89 near_w256 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w1369 : |w ^ 1369 - (0 : ℝ)| ≤ (3 / 40000000000000000000000000000000 : ℝ) := by
  rw [show w ^ 1369 = w ^ 345 * w ^ 1024 by rw [← pow_add]]
  exact near_mul near_w345 near_w1024 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w113 : |w ^ 113 - (538833426428663946780941449 / 200000000000000000000000000000 : ℝ)| ≤ (17 / 50000000000000000000000 : ℝ) := by
  rw [show w ^ 113 = w ^ 49 * w ^ 64 by rw [← pow_add]]
  exact near_mul near_w49 near_w64 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w241 : |w ^ 241 - (3309443558509064794591453 / 1000000000000000000000000000000 : ℝ)| ≤ (91 / 100000000000000000000000000 : ℝ) := by
  rw [show w ^ 241 = w ^ 113 * w ^ 128 by rw [← pow_add]]
  exact near_mul near_w113 near_w128 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w497 : |w ^ 497 - (124840608741138299 / 25000000000000000000000000000 : ℝ)| ≤ (1 / 312500000000000000000000000000 : ℝ) := by
  rw [show w ^ 497 = w ^ 241 * w ^ 256 by rw [← pow_add]]
  exact near_mul near_w241 near_w256 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w1521 : |w ^ 1521 - (0 : ℝ)| ≤ (13 / 500000000000000000000000000000000000 : ℝ) := by
  rw [show w ^ 1521 = w ^ 497 * w ^ 1024 by rw [← pow_add]]
  exact near_mul near_w497 near_w1024 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w145 : |w ^ 145 - (504379172592968697934106129 / 1000000000000000000000000000000 : ℝ)| ≤ (21 / 250000000000000000000000 : ℝ) := by
  rw [show w ^ 145 = w ^ 17 * w ^ 128 by rw [← pow_add]]
  exact near_mul near_w17 near_w128 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w657 : |w ^ 657 - (143545287164013 / 125000000000000000000000000000 : ℝ)| ≤ (29 / 100000000000000000000000000000000 : ℝ) := by
  rw [show w ^ 657 = w ^ 145 * w ^ 512 by rw [← pow_add]]
  exact near_mul near_w145 near_w512 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w1681 : |w ^ 1681 - (0 : ℝ)| ≤ (3 / 500000000000000000000000000000000000000 : ℝ) := by
  rw [show w ^ 1681 = w ^ 657 * w ^ 1024 by rw [← pow_add]]
  exact near_mul near_w657 near_w1024 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w161 : |w ^ 161 - (4364690428206812006351329 / 20000000000000000000000000000 : ℝ)| ≤ (1 / 25000000000000000000000 : ℝ) := by
  rw [show w ^ 161 = w ^ 33 * w ^ 128 by rw [← pow_add]]
  exact near_mul near_w33 near_w128 (by norm_num [abs_of_nonneg, abs_of_nonpos])

theorem near_w2209 : |w ^ 2209 - (0 : ℝ)| ≤ (59 / 10000000000000000000000000000000000000000000000000000 : ℝ) := by
  rw [show w ^ 2209 = w ^ 161 * w ^ 2048 by rw [← pow_add]]
  exact near_mul near_w161 near_w2048 (by norm_num [abs_of_nonneg, abs_of_nonpos])

/-- The term `(−1)^ℓ (u − 3ℓ)^d e^{−β(u−3ℓ)²}` of `S_d(u)`, with `β = 5π/3`. -/
noncomputable def s7Term (d : ℕ) (u : ℝ) (l : ℤ) : ℝ :=
  (-1) ^ l * (u - 3 * l) ^ d * Real.exp (-(5 * Real.pi / 3) * (u - 3 * l) ^ 2)

/-- `S_d(u)`. -/
noncomputable def s7Sum (d : ℕ) (u : ℝ) : ℝ := ∑' l : ℤ, s7Term d u l

theorem s7_exp (m : ℕ) {x : ℝ} (hx : x ^ 2 = (m / 10) ^ 2) :
    Real.exp (-(5 * Real.pi / 3) * x ^ 2) = w ^ (m ^ 2) := by
  unfold w
  rw [← Real.exp_nat_mul]
  congr 1
  rw [hx]
  push_cast
  ring

theorem summable_s7Term (d : ℕ) (u : ℝ) : Summable (s7Term d u) := by
  have hc : 0 < (((5 * Real.pi / 3 : ℝ)) : ℂ).re := by
    rw [Complex.ofReal_re]; positivity
  have h := summable_norm_polyGauss_shift hc (Polynomial.X ^ d) (β := 1 / 3) (by norm_num) u
  refine Summable.of_norm (h.congr fun l => ?_)
  have e : polyGauss (((5 * Real.pi / 3 : ℝ)) : ℂ) (Polynomial.X ^ d) (u - l / (1 / 3)) =
      (((u - 3 * l) ^ d * Real.exp (-(5 * Real.pi / 3) * (u - 3 * l) ^ 2) : ℝ) : ℂ) := by
    have e' : u - (l : ℝ) / (1 / 3) = u - 3 * l := by ring
    simp only [polyGauss, Polynomial.eval_pow, Polynomial.eval_X, e']
    push_cast
    ring_nf
  rw [e, Complex.norm_real]
  simp [s7Term, norm_mul, norm_pow, norm_zpow, mul_assoc]

theorem abs_s7Term_le {d : ℕ} (hd : d = 0 ∨ d = 2) {u : ℝ} (hu : |u| ≤ 17 / 10) {l : ℤ} {n : ℕ}
    (hl : |(l : ℝ)| = n + 2) : |s7Term d u l| ≤ Real.exp (-72) * (1 / 2) ^ n := by
  set v : ℝ := u - 3 * l with hv
  have hv1 : 43 / 10 + 3 * (n : ℝ) ≤ |v| := by
    have h := abs_sub_abs_le_abs_sub (3 * (l : ℝ)) u
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_sub_comm, ← hv] at h
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hv2 : 18 + 7 * (n : ℝ) ≤ v ^ 2 := by
    rw [← sq_abs]
    nlinarith [hv1, abs_nonneg v]
  have hpow : |v| ^ d ≤ Real.exp (v ^ 2) := by
    rcases hd with rfl | rfl
    · simpa using Real.one_le_exp (sq_nonneg v)
    · rw [sq_abs]
      linarith [Real.add_one_le_exp (v ^ 2)]
  have hhalf : Real.exp (-28) ≤ 1 / 2 := by
    have h := Real.add_one_le_exp (28 : ℝ)
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have h1 : |s7Term d u l| = |v| ^ d * Real.exp (-(5 * Real.pi / 3) * v ^ 2) := by
    rw [s7Term, ← hv, abs_mul, abs_mul, abs_pow, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      Real.abs_exp]
  have h2 : Real.exp (-72) * Real.exp (-28) ^ n = Real.exp (-72 + n * (-28)) := by
    rw [Real.exp_add, Real.exp_nat_mul]
  have h3 : |s7Term d u l| ≤ Real.exp (-72 + n * (-28)) := by
    rw [h1]
    refine (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [Real.pi_gt_three, sq_nonneg v]
  refine h3.trans (h2 ▸ ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hhalf n) (Real.exp_pos _).le

/-- The terms with `|ℓ| ≥ 2` contribute at most `10⁻³⁰`. -/
theorem s7Sum_tail {d : ℕ} (hd : d = 0 ∨ d = 2) {u : ℝ} (hu : |u| ≤ 17 / 10) :
    |s7Sum d u - (s7Term d u 0 + s7Term d u 1 + s7Term d u (-1))| ≤ 1 / 10 ^ 30 := by
  have hf := summable_s7Term d u
  have hpos : Summable fun n : ℕ => s7Term d u n := hf.comp_injective Nat.cast_injective
  have hneg : Summable fun n : ℕ => s7Term d u (-(n + 1)) :=
    hf.comp_injective fun a b h => by simpa using h
  have hsplit : s7Sum d u = (s7Term d u 0 + s7Term d u 1 + ∑' n : ℕ, s7Term d u ((n + 2 : ℕ))) +
      (s7Term d u (-1) + ∑' n : ℕ, s7Term d u (-(((n + 1 : ℕ) : ℤ) + 1))) := by
    rw [s7Sum, tsum_of_nat_of_neg_add_one hpos hneg, ← hpos.sum_add_tsum_nat_add 2,
      ← hneg.sum_add_tsum_nat_add 1]
    simp [Finset.sum_range_succ]
  have hgeo := (hasSum_geometric_two.mul_left (Real.exp (-72)))
  have b1 : ‖∑' n : ℕ, s7Term d u ((n + 2 : ℕ))‖ ≤ Real.exp (-72) * 2 := by
    refine tsum_of_norm_bounded hgeo fun n => ?_
    refine abs_s7Term_le hd hu ?_
    rw [Int.cast_natCast, Nat.abs_cast]
    push_cast; ring
  have b2 : ‖∑' n : ℕ, s7Term d u (-(((n + 1 : ℕ) : ℤ) + 1))‖ ≤ Real.exp (-72) * 2 := by
    refine tsum_of_norm_bounded hgeo fun n => ?_
    refine abs_s7Term_le hd hu ?_
    rw [Int.cast_neg, abs_neg, abs_of_nonneg (by positivity)]
    push_cast; ring
  have he : Real.exp (-72) ≤ 1 / 10 ^ 30 / 4 := by
    have h1 : Real.exp (-72) = Real.exp (-1) ^ 72 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_d9.le 72).trans ?_
    norm_num
  rw [hsplit, show ∀ a b c t s : ℝ, a + b + t + (c + s) - (a + b + c) = t + s by intros; ring]
  refine (abs_add_le _ _).trans ?_
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  linarith

theorem near_S0_3 : |s7Sum 0 (3 / 10) - (624228433648569681885273727997 / 1000000000000000000000000000000 : ℝ)| ≤ (31 / 5000000000000000000000 : ℝ) := by
  have ht := abs_le.mp (s7Sum_tail (d := 0) (u := 3 / 10) (by norm_num) (by rw [abs_le]; norm_num))
  have h1 : s7Term 0 (3 / 10) (0) = (1 : ℝ) * w ^ 9 := by
    rw [s7Term, s7_exp 3 (by norm_num)]
    norm_num
  have h2 : s7Term 0 (3 / 10) (1) = ((-1) : ℝ) * w ^ 729 := by
    rw [s7Term, s7_exp 27 (by norm_num)]
    norm_num
  have h0 : s7Term 0 (3 / 10) (-1) = ((-1) : ℝ) * w ^ 1089 := by
    rw [s7Term, s7_exp 33 (by norm_num)]
    norm_num
  rw [h1, h2, h0] at ht
  have n0 := abs_le.mp near_w9
  have n1 := abs_le.mp near_w729
  have n2 := abs_le.mp near_w1089
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2, n0.1, n0.2, n1.1, n1.2, n2.1, n2.2]

theorem near_S0_9 : |s7Sum 0 (9 / 10) - (7195515678547237379250670741 / 500000000000000000000000000000 : ℝ)| ≤ (7 / 5000000000000000000000 : ℝ) := by
  have ht := abs_le.mp (s7Sum_tail (d := 0) (u := 9 / 10) (by norm_num) (by rw [abs_le]; norm_num))
  have h1 : s7Term 0 (9 / 10) (0) = (1 : ℝ) * w ^ 81 := by
    rw [s7Term, s7_exp 9 (by norm_num)]
    norm_num
  have h2 : s7Term 0 (9 / 10) (1) = ((-1) : ℝ) * w ^ 441 := by
    rw [s7Term, s7_exp 21 (by norm_num)]
    norm_num
  have h0 : s7Term 0 (9 / 10) (-1) = ((-1) : ℝ) * w ^ 1521 := by
    rw [s7Term, s7_exp 39 (by norm_num)]
    norm_num
  rw [h1, h2, h0] at ht
  have n0 := abs_le.mp near_w81
  have n1 := abs_le.mp near_w441
  have n2 := abs_le.mp near_w1521
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2, n0.1, n0.2, n1.1, n1.2, n2.1, n2.2]

theorem near_S0_m7 : |s7Sum 0 (-7 / 10) - (7687043010248002436425613879 / 100000000000000000000000000000 : ℝ)| ≤ (21 / 5000000000000000000000 : ℝ) := by
  have ht := abs_le.mp (s7Sum_tail (d := 0) (u := -7 / 10) (by norm_num) (by rw [abs_le]; norm_num))
  have h1 : s7Term 0 (-7 / 10) (0) = (1 : ℝ) * w ^ 49 := by
    rw [s7Term, s7_exp 7 (by norm_num)]
    norm_num
  have h2 : s7Term 0 (-7 / 10) (1) = ((-1) : ℝ) * w ^ 1369 := by
    rw [s7Term, s7_exp 37 (by norm_num)]
    norm_num
  have h0 : s7Term 0 (-7 / 10) (-1) = ((-1) : ℝ) * w ^ 529 := by
    rw [s7Term, s7_exp 23 (by norm_num)]
    norm_num
  rw [h1, h2, h0] at ht
  have n0 := abs_le.mp near_w49
  have n1 := abs_le.mp near_w1369
  have n2 := abs_le.mp near_w529
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2, n0.1, n0.2, n1.1, n1.2, n2.1, n2.2]

theorem near_S0_m17 : |s7Sum 0 (-17 / 10) - ((-143283052473049474629925041) / 1000000000000000000000000000000 : ℝ)| ≤ (29 / 1000000000000000000000000 : ℝ) := by
  have ht := abs_le.mp (s7Sum_tail (d := 0) (u := -17 / 10) (by norm_num) (by rw [abs_le]; norm_num))
  have h1 : s7Term 0 (-17 / 10) (0) = (1 : ℝ) * w ^ 289 := by
    rw [s7Term, s7_exp 17 (by norm_num)]
    norm_num
  have h2 : s7Term 0 (-17 / 10) (1) = ((-1) : ℝ) * w ^ 2209 := by
    rw [s7Term, s7_exp 47 (by norm_num)]
    norm_num
  have h0 : s7Term 0 (-17 / 10) (-1) = ((-1) : ℝ) * w ^ 169 := by
    rw [s7Term, s7_exp 13 (by norm_num)]
    norm_num
  rw [h1, h2, h0] at ht
  have n0 := abs_le.mp near_w289
  have n1 := abs_le.mp near_w2209
  have n2 := abs_le.mp near_w169
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2, n0.1, n0.2, n1.1, n1.2, n2.1, n2.2]

theorem near_S0_m1 : |s7Sum 0 (-1 / 10) - (189797457230822606954314035497 / 200000000000000000000000000000 : ℝ)| ≤ (11 / 10000000000000000000000 : ℝ) := by
  have ht := abs_le.mp (s7Sum_tail (d := 0) (u := -1 / 10) (by norm_num) (by rw [abs_le]; norm_num))
  have h1 : s7Term 0 (-1 / 10) (0) = (1 : ℝ) * w ^ 1 := by
    rw [s7Term, s7_exp 1 (by norm_num)]
    norm_num
  have h2 : s7Term 0 (-1 / 10) (1) = ((-1) : ℝ) * w ^ 961 := by
    rw [s7Term, s7_exp 31 (by norm_num)]
    norm_num
  have h0 : s7Term 0 (-1 / 10) (-1) = ((-1) : ℝ) * w ^ 841 := by
    rw [s7Term, s7_exp 29 (by norm_num)]
    norm_num
  rw [h1, h2, h0] at ht
  have n0 := abs_le.mp near_w1
  have n1 := abs_le.mp near_w961
  have n2 := abs_le.mp near_w841
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2, n0.1, n0.2, n1.1, n1.2, n2.1, n2.2]

theorem near_S0_m11 : |s7Sum 0 (-11 / 10) - (221521653726933547591933203 / 125000000000000000000000000000 : ℝ)| ≤ (1 / 4000000000000000000000 : ℝ) := by
  have ht := abs_le.mp (s7Sum_tail (d := 0) (u := -11 / 10) (by norm_num) (by rw [abs_le]; norm_num))
  have h1 : s7Term 0 (-11 / 10) (0) = (1 : ℝ) * w ^ 121 := by
    rw [s7Term, s7_exp 11 (by norm_num)]
    norm_num
  have h2 : s7Term 0 (-11 / 10) (1) = ((-1) : ℝ) * w ^ 1681 := by
    rw [s7Term, s7_exp 41 (by norm_num)]
    norm_num
  have h0 : s7Term 0 (-11 / 10) (-1) = ((-1) : ℝ) * w ^ 361 := by
    rw [s7Term, s7_exp 19 (by norm_num)]
    norm_num
  rw [h1, h2, h0] at ht
  have n0 := abs_le.mp near_w121
  have n1 := abs_le.mp near_w1681
  have n2 := abs_le.mp near_w361
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2, n0.1, n0.2, n1.1, n1.2, n2.1, n2.2]

theorem near_S2_3 : |s7Sum 2 (3 / 10) - (11236111805674216150695452983 / 200000000000000000000000000000 : ℝ)| ≤ (11 / 20000000000000000000000 : ℝ) := by
  have ht := abs_le.mp (s7Sum_tail (d := 2) (u := 3 / 10) (by norm_num) (by rw [abs_le]; norm_num))
  have h1 : s7Term 2 (3 / 10) (0) = (9 / 100 : ℝ) * w ^ 9 := by
    rw [s7Term, s7_exp 3 (by norm_num)]
    norm_num
  have h2 : s7Term 2 (3 / 10) (1) = ((-729) / 100 : ℝ) * w ^ 729 := by
    rw [s7Term, s7_exp 27 (by norm_num)]
    norm_num
  have h0 : s7Term 2 (3 / 10) (-1) = ((-1089) / 100 : ℝ) * w ^ 1089 := by
    rw [s7Term, s7_exp 33 (by norm_num)]
    norm_num
  rw [h1, h2, h0] at ht
  have n0 := abs_le.mp near_w9
  have n1 := abs_le.mp near_w729
  have n2 := abs_le.mp near_w1089
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2, n0.1, n0.2, n1.1, n1.2, n2.1, n2.2]

theorem near_S2_9 : |s7Sum 2 (9 / 10) - (46626940247413376875232739 / 4000000000000000000000000000 : ℝ)| ≤ (11 / 10000000000000000000000 : ℝ) := by
  have ht := abs_le.mp (s7Sum_tail (d := 2) (u := 9 / 10) (by norm_num) (by rw [abs_le]; norm_num))
  have h1 : s7Term 2 (9 / 10) (0) = (81 / 100 : ℝ) * w ^ 81 := by
    rw [s7Term, s7_exp 9 (by norm_num)]
    norm_num
  have h2 : s7Term 2 (9 / 10) (1) = ((-441) / 100 : ℝ) * w ^ 441 := by
    rw [s7Term, s7_exp 21 (by norm_num)]
    norm_num
  have h0 : s7Term 2 (9 / 10) (-1) = ((-1521) / 100 : ℝ) * w ^ 1521 := by
    rw [s7Term, s7_exp 39 (by norm_num)]
    norm_num
  rw [h1, h2, h0] at ht
  have n0 := abs_le.mp near_w81
  have n1 := abs_le.mp near_w441
  have n2 := abs_le.mp near_w1521
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2, n0.1, n0.2, n1.1, n1.2, n2.1, n2.2]

theorem near_S2_m7 : |s7Sum 2 (-7 / 10) - (7533302149145572856516911573 / 200000000000000000000000000000 : ℝ)| ≤ (21 / 10000000000000000000000 : ℝ) := by
  have ht := abs_le.mp (s7Sum_tail (d := 2) (u := -7 / 10) (by norm_num) (by rw [abs_le]; norm_num))
  have h1 : s7Term 2 (-7 / 10) (0) = (49 / 100 : ℝ) * w ^ 49 := by
    rw [s7Term, s7_exp 7 (by norm_num)]
    norm_num
  have h2 : s7Term 2 (-7 / 10) (1) = ((-1369) / 100 : ℝ) * w ^ 1369 := by
    rw [s7Term, s7_exp 37 (by norm_num)]
    norm_num
  have h0 : s7Term 2 (-7 / 10) (-1) = ((-529) / 100 : ℝ) * w ^ 529 := by
    rw [s7Term, s7_exp 23 (by norm_num)]
    norm_num
  rw [h1, h2, h0] at ht
  have n0 := abs_le.mp near_w49
  have n1 := abs_le.mp near_w1369
  have n2 := abs_le.mp near_w529
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2, n0.1, n0.2, n1.1, n1.2, n2.1, n2.2]

theorem near_S2_m17 : |s7Sum 2 (-17 / 10) - ((-241826670471246041995644503) / 1000000000000000000000000000000 : ℝ)| ≤ (3 / 62500000000000000000000 : ℝ) := by
  have ht := abs_le.mp (s7Sum_tail (d := 2) (u := -17 / 10) (by norm_num) (by rw [abs_le]; norm_num))
  have h1 : s7Term 2 (-17 / 10) (0) = (289 / 100 : ℝ) * w ^ 289 := by
    rw [s7Term, s7_exp 17 (by norm_num)]
    norm_num
  have h2 : s7Term 2 (-17 / 10) (1) = ((-2209) / 100 : ℝ) * w ^ 2209 := by
    rw [s7Term, s7_exp 47 (by norm_num)]
    norm_num
  have h0 : s7Term 2 (-17 / 10) (-1) = ((-169) / 100 : ℝ) * w ^ 169 := by
    rw [s7Term, s7_exp 13 (by norm_num)]
    norm_num
  rw [h1, h2, h0] at ht
  have n0 := abs_le.mp near_w289
  have n1 := abs_le.mp near_w2209
  have n2 := abs_le.mp near_w169
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2, n0.1, n0.2, n1.1, n1.2, n2.1, n2.2]

theorem near_S2_m1 : |s7Sum 2 (-1 / 10) - (4744936430770564857508736409 / 500000000000000000000000000000 : ℝ)| ≤ (11 / 1000000000000000000000000 : ℝ) := by
  have ht := abs_le.mp (s7Sum_tail (d := 2) (u := -1 / 10) (by norm_num) (by rw [abs_le]; norm_num))
  have h1 : s7Term 2 (-1 / 10) (0) = (1 / 100 : ℝ) * w ^ 1 := by
    rw [s7Term, s7_exp 1 (by norm_num)]
    norm_num
  have h2 : s7Term 2 (-1 / 10) (1) = ((-961) / 100 : ℝ) * w ^ 961 := by
    rw [s7Term, s7_exp 31 (by norm_num)]
    norm_num
  have h0 : s7Term 2 (-1 / 10) (-1) = ((-841) / 100 : ℝ) * w ^ 841 := by
    rw [s7Term, s7_exp 29 (by norm_num)]
    norm_num
  rw [h1, h2, h0] at ht
  have n0 := abs_le.mp near_w1
  have n1 := abs_le.mp near_w961
  have n2 := abs_le.mp near_w841
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2, n0.1, n0.2, n1.1, n1.2, n2.1, n2.2]

theorem near_S2_m11 : |s7Sum 2 (-11 / 10) - (2144314775605550335309266173 / 1000000000000000000000000000000 : ℝ)| ≤ (3 / 10000000000000000000000 : ℝ) := by
  have ht := abs_le.mp (s7Sum_tail (d := 2) (u := -11 / 10) (by norm_num) (by rw [abs_le]; norm_num))
  have h1 : s7Term 2 (-11 / 10) (0) = (121 / 100 : ℝ) * w ^ 121 := by
    rw [s7Term, s7_exp 11 (by norm_num)]
    norm_num
  have h2 : s7Term 2 (-11 / 10) (1) = ((-1681) / 100 : ℝ) * w ^ 1681 := by
    rw [s7Term, s7_exp 41 (by norm_num)]
    norm_num
  have h0 : s7Term 2 (-11 / 10) (-1) = ((-361) / 100 : ℝ) * w ^ 361 := by
    rw [s7Term, s7_exp 19 (by norm_num)]
    norm_num
  rw [h1, h2, h0] at ht
  have n0 := abs_le.mp near_w121
  have n1 := abs_le.mp near_w1681
  have n2 := abs_le.mp near_w361
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2, n0.1, n0.2, n1.1, n1.2, n2.1, n2.2]

/-- The matrix `B_d` of §7. -/
noncomputable def s7B (d : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![s7Sum d (3 / 10), s7Sum d (-7 / 10) - s7Sum d (-17 / 10);
     s7Sum d (9 / 10), s7Sum d (-1 / 10) - s7Sum d (-11 / 10)]

theorem near_B0_a : |s7B 0 0 0 - (624228433648569681885273727997 / 1000000000000000000000000000000 : ℝ)| ≤ (31 / 5000000000000000000000 : ℝ) := by
  show |s7Sum 0 (3 / 10) - _| ≤ _
  exact near_S0_3

theorem near_B0_b : |s7B 0 0 1 - (77013713154953073838886063831 / 1000000000000000000000000000000 : ℝ)| ≤ (4229 / 1000000000000000000000000 : ℝ) := by
  show |s7Sum 0 (-7 / 10) - s7Sum 0 (-17 / 10) - _| ≤ _
  have h1 := abs_le.mp near_S0_m7
  have h2 := abs_le.mp near_S0_m17
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem near_B0_c : |s7B 0 1 0 - (7195515678547237379250670741 / 500000000000000000000000000000 : ℝ)| ≤ (7 / 5000000000000000000000 : ℝ) := by
  show |s7Sum 0 (9 / 10) - _| ≤ _
  exact near_S0_9

theorem near_B0_e : |s7B 0 1 1 - (947215112924297566390834711861 / 1000000000000000000000000000000 : ℝ)| ≤ (27 / 20000000000000000000000 : ℝ) := by
  show |s7Sum 0 (-1 / 10) - s7Sum 0 (-11 / 10) - _| ≤ _
  have h1 := abs_le.mp near_S0_m1
  have h2 := abs_le.mp near_S0_m11
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem near_B2_a : |s7B 2 0 0 - (11236111805674216150695452983 / 200000000000000000000000000000 : ℝ)| ≤ (11 / 20000000000000000000000 : ℝ) := by
  show |s7Sum 2 (3 / 10) - _| ≤ _
  exact near_S2_3

theorem near_B2_b : |s7B 2 0 1 - (296158886064055549410782831 / 7812500000000000000000000000 : ℝ)| ≤ (537 / 250000000000000000000000 : ℝ) := by
  show |s7Sum 2 (-7 / 10) - s7Sum 2 (-17 / 10) - _| ≤ _
  have h1 := abs_le.mp near_S2_m7
  have h2 := abs_le.mp near_S2_m17
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem near_B2_c : |s7B 2 1 0 - (46626940247413376875232739 / 4000000000000000000000000000 : ℝ)| ≤ (11 / 10000000000000000000000 : ℝ) := by
  show |s7Sum 2 (9 / 10) - _| ≤ _
  exact near_S2_9

theorem near_B2_e : |s7B 2 1 1 - (1469111617187115875941641329 / 200000000000000000000000000000 : ℝ)| ≤ (311 / 1000000000000000000000000 : ℝ) := by
  show |s7Sum 2 (-1 / 10) - s7Sum 2 (-11 / 10) - _| ≤ _
  have h1 := abs_le.mp near_S2_m1
  have h2 := abs_le.mp near_S2_m11
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- `det(B_2 − z B_0)`. -/
noncomputable def s7Pencil (z : ℝ) : ℝ := (s7B 2 - z • s7B 0).det

theorem s7Pencil_eq (z : ℝ) : s7Pencil z =
    (s7B 2 0 0 - z * s7B 0 0 0) * (s7B 2 1 1 - z * s7B 0 1 1) -
      (s7B 2 0 1 - z * s7B 0 0 1) * (s7B 2 1 0 - z * s7B 0 1 0) := by
  simp [s7Pencil, Matrix.det_fin_two]

theorem s7Pencil_minus_lo : 0 < s7Pencil ((-128879225709) / 250000000000000 : ℝ) := by
  have ha : |(s7B 2 0 0 - ((-128879225709) / 250000000000000 : ℝ) * s7B 0 0 0) - (14125589834286939730786022750183773235474873 / 250000000000000000000000000000000000000000000 : ℝ)| ≤ (691495255996979 / 1250000000000000000000000000000000000 : ℝ) :=
    near_sub_mul near_B2_a near_B0_a (by norm_num [abs_of_nonneg, abs_of_nonpos])
  have hb : |(s7B 2 0 1 - ((-128879225709) / 250000000000000 : ℝ) * s7B 0 0 1) - (9487009821770162960839635732121610030231179 / 250000000000000000000000000000000000000000000 : ℝ)| ≤ (537545030245523361 / 250000000000000000000000000000000000000 : ℝ) :=
    near_sub_mul near_B2_b near_B0_b (by norm_num [abs_of_nonneg, abs_of_nonpos])
  have hc : |(s7B 2 1 0 - ((-128879225709) / 250000000000000 : ℝ) * s7B 0 1 0) - (1458019235220896165046441942577718981280369 / 125000000000000000000000000000000000000000000 : ℝ)| ≤ (1375902154579963 / 1250000000000000000000000000000000000 : ℝ) :=
    near_sub_mul near_B2_c near_B0_c (by norm_num [abs_of_nonneg, abs_of_nonpos])
  have he : |(s7B 2 1 1 - ((-128879225709) / 250000000000000 : ℝ) * s7B 0 1 1) - (1958465871817441314016215460588845798434449 / 250000000000000000000000000000000000000000000 : ℝ)| ≤ (1558479739094143 / 5000000000000000000000000000000000000 : ℝ) :=
    near_sub_mul near_B2_e near_B0_e (by norm_num [abs_of_nonneg, abs_of_nonpos])
  have h1 : |_ - (110657942438969431196687859 / 250000000000000000000000000000 : ℝ)| ≤ (11 / 500000000000000000000000 : ℝ) := near_mul ha he (by norm_num [abs_of_nonneg, abs_of_nonpos])
  have h2 : |_ - (221315884877927414934011173 / 500000000000000000000000000000 : ℝ)| ≤ (67 / 1000000000000000000000000 : ℝ) := near_mul hb hc (by norm_num [abs_of_nonneg, abs_of_nonpos])
  rw [s7Pencil_eq]
  have g1 := abs_le.mp h1
  have g2 := abs_le.mp h2
  linarith [g1.1, g1.2, g2.1, g2.2]

theorem s7Pencil_minus_hi : s7Pencil ((-2577584514177) / 5000000000000000 : ℝ) < 0 := by
  have ha : |(s7B 2 0 0 - ((-2577584514177) / 5000000000000000 : ℝ) * s7B 0 0 0) - (282511796685736921930419509294629808888313469 / 5000000000000000000000000000000000000000000000 : ℝ)| ≤ (13829905119939487 / 25000000000000000000000000000000000000 : ℝ) :=
    near_sub_mul near_B2_a near_B0_a (by norm_num [abs_of_nonneg, abs_of_nonpos])
  have hb : |(s7B 2 0 1 - ((-2577584514177) / 5000000000000000 : ℝ) * s7B 0 0 1) - (189740196435403028175653249783210683946432087 / 5000000000000000000000000000000000000000000000 : ℝ)| ≤ (10750900604910454533 / 5000000000000000000000000000000000000000 : ℝ) :=
    near_sub_mul near_B2_b near_B0_b (by norm_num [abs_of_nonneg, abs_of_nonpos])
  have hc : |(s7B 2 1 0 - ((-2577584514177) / 5000000000000000 : ℝ) * s7B 0 1 0) - (29160384704417901714381803209842241873595157 / 2500000000000000000000000000000000000000000000 : ℝ)| ≤ (27518043091599239 / 25000000000000000000000000000000000000 : ℝ) :=
    near_sub_mul near_B2_c near_B0_c (by norm_num [abs_of_nonneg, abs_of_nonpos])
  have he : |(s7B 2 1 1 - ((-2577584514177) / 5000000000000000 : ℝ) * s7B 0 1 1) - (39169317436345984634985536319077743464553397 / 5000000000000000000000000000000000000000000000 : ℝ)| ≤ (31169594781882779 / 100000000000000000000000000000000000000 : ℝ) :=
    near_sub_mul near_B2_e near_B0_e (by norm_num [abs_of_nonneg, abs_of_nonpos])
  have h1 : |_ - (1729030350608760463989621 / 3906250000000000000000000000 : ℝ)| ≤ (11 / 500000000000000000000000 : ℝ) := near_mul ha he (by norm_num [abs_of_nonneg, abs_of_nonpos])
  have h2 : |_ - (442631769755853963221287607 / 1000000000000000000000000000000 : ℝ)| ≤ (67 / 1000000000000000000000000 : ℝ) := near_mul hb hc (by norm_num [abs_of_nonneg, abs_of_nonpos])
  rw [s7Pencil_eq]
  have g1 := abs_le.mp h1
  have g2 := abs_le.mp h2
  linarith [g1.1, g1.2, g2.1, g2.2]

theorem s7Pencil_plus_lo : s7Pencil (240021206894931 / 2500000000000000 : ℝ) < 0 := by
  have ha : |(s7B 2 0 0 - (240021206894931 / 2500000000000000 : ℝ) * s7B 0 0 0) - ((-9376664451534349690994705525725807052083207) / 2500000000000000000000000000000000000000000000 : ℝ)| ≤ (14315657413742861 / 12500000000000000000000000000000000000 : ℝ) :=
    near_sub_mul near_B2_a near_B0_a (by norm_num [abs_of_nonneg, abs_of_nonpos])
  have hb : |(s7B 2 0 1 - (240021206894931 / 2500000000000000 : ℝ) * s7B 0 0 1) - (76285919161585914827758713858982255823659339 / 2500000000000000000000000000000000000000000000 : ℝ)| ≤ (6385049683958663199 / 2500000000000000000000000000000000000000 : ℝ) :=
    near_sub_mul near_B2_b near_B0_b (by norm_num [abs_of_nonneg, abs_of_nonpos])
  have hc : |(s7B 2 1 0 - (240021206894931 / 2500000000000000 : ℝ) * s7B 0 1 0) - (12843842469920373988056247874886084337086129 / 1250000000000000000000000000000000000000000000 : ℝ)| ≤ (15430148448264517 / 12500000000000000000000000000000000000 : ℝ) :=
    near_sub_mul near_B2_c near_B0_c (by norm_num [abs_of_nonneg, abs_of_nonpos])
  have he : |(s7B 2 1 1 - (240021206894931 / 2500000000000000 : ℝ) * s7B 0 1 1) - ((-208987819378369308363177243662755823886476591) / 2500000000000000000000000000000000000000000000 : ℝ)| ≤ (22030572586163137 / 50000000000000000000000000000000000000 : ℝ) :=
    near_sub_mul near_B2_e near_B0_e (by norm_num [abs_of_nonneg, abs_of_nonpos])
  have h1 : |_ - (62707477016602783641118401 / 200000000000000000000000000000 : ℝ)| ≤ (49 / 500000000000000000000000 : ℝ) := near_mul ha he (by norm_num [abs_of_nonneg, abs_of_nonpos])
  have h2 : |_ - (156768692541518339505323129 / 500000000000000000000000000000 : ℝ)| ≤ (1 / 15625000000000000000000 : ℝ) := near_mul hb hc (by norm_num [abs_of_nonneg, abs_of_nonpos])
  rw [s7Pencil_eq]
  have g1 := abs_le.mp h1
  have g2 := abs_le.mp h2
  linarith [g1.1, g1.2, g2.1, g2.2]

theorem s7Pencil_plus_hi : 0 < s7Pencil (96008482757973 / 1000000000000000 : ℝ) := by
  have ha : |(s7B 2 0 0 - (96008482757973 / 1000000000000000 : ℝ) * s7B 0 0 0) - ((-3750665780614114413458071352099453985070081) / 1000000000000000000000000000000000000000000000 : ℝ)| ≤ (5726262965497163 / 5000000000000000000000000000000000000 : ℝ) :=
    near_sub_mul near_B2_a near_B0_a (by norm_num [abs_of_nonneg, abs_of_nonpos])
  have hb : |(s7B 2 0 1 - (96008482757973 / 1000000000000000 : ℝ) * s7B 0 0 1) - (30514367664634319722875592571748598997825437 / 1000000000000000000000000000000000000000000000 : ℝ)| ≤ (2554019873583467817 / 1000000000000000000000000000000000000000 : ℝ) :=
    near_sub_mul near_B2_b near_B0_b (by norm_num [abs_of_nonneg, abs_of_nonpos])
  have hc : |(s7B 2 1 0 - (96008482757973 / 1000000000000000 : ℝ) * s7B 0 1 0) - (5137536987968145277913092021612006184432007 / 500000000000000000000000000000000000000000000 : ℝ)| ≤ (6172059379305811 / 5000000000000000000000000000000000000 : ℝ) :=
    near_sub_mul near_B2_c near_B0_c (by norm_num [abs_of_nonneg, abs_of_nonpos])
  have he : |(s7B 2 1 1 - (96008482757973 / 1000000000000000 : ℝ) * s7B 0 1 1) - ((-83595127751348291674338652043642164055417753) / 1000000000000000000000000000000000000000000000 : ℝ)| ≤ (8812229034465271 / 20000000000000000000000000000000000000 : ℝ) :=
    near_sub_mul near_B2_e near_B0_e (by norm_num [abs_of_nonneg, abs_of_nonpos])
  have h1 : |_ - (156768692541523679645686343 / 500000000000000000000000000000 : ℝ)| ≤ (49 / 500000000000000000000000 : ℝ) := near_mul ha he (by norm_num [abs_of_nonneg, abs_of_nonpos])
  have h2 : |_ - (156768692541517970368876609 / 500000000000000000000000000000 : ℝ)| ≤ (1 / 15625000000000000000000 : ℝ) := near_mul hb hc (by norm_num [abs_of_nonneg, abs_of_nonpos])
  rw [s7Pencil_eq]
  have g1 := abs_le.mp h1
  have g2 := abs_le.mp h2
  linarith [g1.1, g1.2, g2.1, g2.2]

/-- `det B_0 > 0`. -/
theorem det_s7B0_pos : 0 < (s7B 0).det := by
  have ha := abs_le.mp near_B0_a
  have h1 : |s7B 0 0 0 * s7B 0 1 1 - _| ≤ 1 / 10 ^ 15 :=
    near_mul near_B0_a near_B0_e (z0 := (147819651567246830490024880441 / 250000000000000000000000000000 : ℝ)) (by norm_num [abs_of_nonneg, abs_of_nonpos])
  have h2 : |s7B 0 0 1 * s7B 0 1 0 - _| ≤ 1 / 10 ^ 15 :=
    near_mul near_B0_b near_B0_c (z0 := (17317293139675139647352367 / 15625000000000000000000000000 : ℝ)) (by norm_num [abs_of_nonneg, abs_of_nonpos])
  rw [Matrix.det_fin_two]
  linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]

/-- `T = B_0⁻¹ B_2`. -/
noncomputable def s7T : Matrix (Fin 2) (Fin 2) ℝ := (s7B 0)⁻¹ * s7B 2

noncomputable def s7Disc : ℝ := s7T.trace ^ 2 - 4 * s7T.det

noncomputable def s7LambdaMinus : ℝ := (s7T.trace - Real.sqrt s7Disc) / (2 * (3 / 5))

noncomputable def s7LambdaPlus : ℝ := (s7T.trace + Real.sqrt s7Disc) / (2 * (3 / 5))

theorem s7Pencil_eq_quadratic (z : ℝ) :
    s7Pencil z = (s7B 0).det * (z ^ 2 - s7T.trace * z + s7T.det) := by
  have hu : IsUnit (s7B 0).det := isUnit_iff_ne_zero.mpr det_s7B0_pos.ne'
  have h2 : s7B 2 = s7B 0 * s7T := by
    rw [s7T, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
  have h3 : s7B 2 - z • s7B 0 = s7B 0 * (s7T - z • 1) := by
    rw [Matrix.mul_sub, ← h2, Matrix.mul_smul, Matrix.mul_one]
  rw [s7Pencil, h3, Matrix.det_mul]
  congr 1
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

theorem quadratic_roots {t p lo hi : ℝ} (h : lo < hi) :
    (0 < lo ^ 2 - t * lo + p → hi ^ 2 - t * hi + p < 0 →
      0 < t ^ 2 - 4 * p ∧ lo < (t - Real.sqrt (t ^ 2 - 4 * p)) / 2 ∧
        (t - Real.sqrt (t ^ 2 - 4 * p)) / 2 < hi) ∧
    (lo ^ 2 - t * lo + p < 0 → 0 < hi ^ 2 - t * hi + p →
      lo < (t + Real.sqrt (t ^ 2 - 4 * p)) / 2 ∧ (t + Real.sqrt (t ^ 2 - 4 * p)) / 2 < hi) := by
  have main : ∀ x : ℝ, x ^ 2 - t * x + p < 0 → 0 < t ^ 2 - 4 * p ∧
      (t - Real.sqrt (t ^ 2 - 4 * p)) / 2 < x ∧ x < (t + Real.sqrt (t ^ 2 - 4 * p)) / 2 := by
    intro x hx
    have hd : (2 * x - t) ^ 2 < t ^ 2 - 4 * p := by nlinarith
    have hd0 : 0 < t ^ 2 - 4 * p := lt_of_le_of_lt (sq_nonneg _) hd
    have hs := Real.sq_sqrt hd0.le
    have := abs_lt_of_sq_lt_sq' (hs.symm ▸ hd) (Real.sqrt_nonneg _)
    exact ⟨hd0, by linarith [this.1], by linarith [this.2]⟩
  have outside : ∀ x : ℝ, 0 < x ^ 2 - t * x + p → 0 < t ^ 2 - 4 * p →
      x < (t - Real.sqrt (t ^ 2 - 4 * p)) / 2 ∨ (t + Real.sqrt (t ^ 2 - 4 * p)) / 2 < x := by
    intro x hx hd0
    have hs := Real.sq_sqrt hd0.le
    have hs0 := Real.sqrt_nonneg (t ^ 2 - 4 * p)
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hc.1) (sub_nonneg.mpr hc.2)]
  constructor
  · intro h1 h2
    obtain ⟨hd0, a, b⟩ := main hi h2
    rcases outside lo h1 hd0 with o | o
    · exact ⟨hd0, o, a⟩
    · linarith
  · intro h1 h2
    obtain ⟨hd0, a, b⟩ := main lo h1
    rcases outside hi h2 hd0 with o | o
    · linarith
    · exact ⟨b, o⟩

private theorem s7_quad_pos {z : ℝ} (hz : 0 < s7Pencil z) : 0 < z ^ 2 - s7T.trace * z + s7T.det := by
  rw [s7Pencil_eq_quadratic] at hz
  exact pos_of_mul_pos_right hz det_s7B0_pos.le

private theorem s7_quad_neg {z : ℝ} (hz : s7Pencil z < 0) : z ^ 2 - s7T.trace * z + s7T.det < 0 := by
  rw [s7Pencil_eq_quadratic] at hz
  exact neg_of_mul_neg_right hz det_s7B0_pos.le

private theorem s7_roots :
    (0 < s7Disc) ∧
    (((-42959741903) / 50000000000000 : ℝ) < s7LambdaMinus ∧ s7LambdaMinus < ((-859194838059) / 1000000000000000 : ℝ)) ∧
    ((80007068964977 / 500000000000000 : ℝ) < s7LambdaPlus ∧ s7LambdaPlus < (32002827585991 / 200000000000000 : ℝ)) := by
  obtain ⟨hd, a, b⟩ := (quadratic_roots (t := s7T.trace) (p := s7T.det) (by norm_num)).1
    (s7_quad_pos s7Pencil_minus_lo) (s7_quad_neg s7Pencil_minus_hi)
  obtain ⟨c, d⟩ := (quadratic_roots (t := s7T.trace) (p := s7T.det) (by norm_num)).2
    (s7_quad_neg s7Pencil_plus_lo) (s7_quad_pos s7Pencil_plus_hi)
  have em : s7LambdaMinus = (s7T.trace - Real.sqrt (s7T.trace ^ 2 - 4 * s7T.det)) / 2 / (3 / 5) := by
    rw [s7LambdaMinus, s7Disc, div_div]
  have ep : s7LambdaPlus = (s7T.trace + Real.sqrt (s7T.trace ^ 2 - 4 * s7T.det)) / 2 / (3 / 5) := by
    rw [s7LambdaPlus, s7Disc, div_div]
  have h35 : (0 : ℝ) < 3 / 5 := by norm_num
  refine ⟨hd, ?_, ?_⟩
  · rw [em, lt_div_iff₀ h35, div_lt_iff₀ h35]
    constructor <;> linarith
  · rw [ep, lt_div_iff₀ h35, div_lt_iff₀ h35]
    constructor <;> linarith

/-- The discriminant is positive. -/
theorem s7_disc_pos : 0 < s7Disc := s7_roots.1

/-- The paper's bracket for `λ₋`. -/
theorem s7LambdaMinus_mem :
    -0.000859194838060 < s7LambdaMinus ∧ s7LambdaMinus < -0.000859194838059 := by
  obtain ⟨a, b⟩ := s7_roots.2.1
  constructor
  · exact lt_of_eq_of_lt (by norm_num) a
  · exact lt_of_lt_of_eq b (by norm_num)

/-- The paper's bracket for `λ₊`. -/
theorem s7LambdaPlus_mem :
    0.160014137929954 < s7LambdaPlus ∧ s7LambdaPlus < 0.160014137929955 := by
  obtain ⟨a, b⟩ := s7_roots.2.2
  constructor
  · exact lt_of_eq_of_lt (by norm_num) a
  · exact lt_of_lt_of_eq b (by norm_num)

/-- `det(B_2 − αλ_± B_0) = 0`. -/
theorem s7_det_eq_zero {lam : ℝ} (h : lam = s7LambdaMinus ∨ lam = s7LambdaPlus) :
    (s7B 2 - (3 / 5 * lam) • s7B 0).det = 0 := by
  have hs := Real.sq_sqrt s7_disc_pos.le
  have hd : s7Disc = s7T.trace ^ 2 - 4 * s7T.det := rfl
  change s7Pencil _ = 0
  rw [s7Pencil_eq_quadratic]
  refine mul_eq_zero_of_right _ ?_
  rcases h with rfl | rfl
  · rw [s7LambdaMinus]
    linear_combination (1 / 4 : ℝ) * hs + (1 / 4 : ℝ) * hd
  · rw [s7LambdaPlus]
    linear_combination (1 / 4 : ℝ) * hs + (1 / 4 : ℝ) * hd

end Frames
