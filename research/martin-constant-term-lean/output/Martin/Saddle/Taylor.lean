import Martin.Saddle.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The centered wave on the central Fourier box

For the square index `t²`, every phase in the box of radius `R * t` has size
at most a constant times `1 / t`. Centering cancels the linear part of the
sine in the weighted sum. Consequently the imaginary error is cubic, while
the real error is quadratic. The estimates use Mathlib's real Taylor bounds.
-/

open Filter

namespace Martin.Saddle

variable {A D : Type*} [Fintype A] [Fintype D]

omit [Fintype A] in
private theorem phase_bound (v : A → D → ℤ) (hv : Small v) (R t : ℕ)
    (ht : 0 < (t : ℝ)) (j : D → ℤ) (hj : j ∈ grid D (R * t)) (a : A) :
    |dot (angle (t ^ 2) j) (v a)| ≤ (Fintype.card D : ℝ) * (2 * Real.pi * R) / t := by
  have ha (i : D) : |angle (t ^ 2) j i| ≤ 2 * Real.pi * R / t := by
    have hji : |(j i : ℝ)| ≤ (R : ℝ) * t := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs, ← Nat.cast_mul]
      exact Nat.cast_le.mpr ((coord_le j i).trans (mem_grid.mp hj))
    rw [angle, Nat.cast_pow, abs_div, abs_mul,
      abs_of_pos (show 0 < 2 * Real.pi by positivity),
      abs_of_pos (show 0 < 2 * (t : ℝ) ^ 2 + 1 by positivity)]
    apply (div_le_div_iff₀ (by positivity) ht).mpr
    calc
      _ ≤ 2 * Real.pi * ((R : ℝ) * t) * t := by gcongr
      _ = 2 * Real.pi * R * (t : ℝ) ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith [sq_nonneg (t : ℝ)]
  unfold dot
  calc
    _ ≤ ∑ i, |angle (t ^ 2) j i * (v a i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : D, 2 * Real.pi * R / t := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : |(v a i : ℝ)| ≤ 1 := by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact_mod_cast hv a i
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hi).trans (ha i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc]

private theorem phase_cos {u b : ℝ} (h : |u| ≤ b) (hb : b ≤ 1) :
    1 - b ^ 2 ≤ Real.cos u := by
  have hu := h.trans hb
  have hc := (abs_sub_le_iff.mp (Real.cos_bound hu)).2
  have h4 : |u| ^ 4 ≤ |u| ^ 2 := pow_le_pow_of_le_one (abs_nonneg _) hu (by decide)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h4 h2
  linarith [sq_nonneg u]

private theorem phase_sin {u b : ℝ} (h : |u| ≤ b) (hb : b ≤ 1) :
    |Real.sin u - u| ≤ b ^ 3 := by
  have hu := h.trans hb
  have h5 : |u| ^ 5 ≤ |u| ^ 3 := pow_le_pow_of_le_one (abs_nonneg _) hu (by decide)
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h 3
  calc
    _ ≤ |Real.sin u - (u - u ^ 3 / 6)| + |(u - u ^ 3 / 6) - u| := abs_sub_le _ _ _
    _ ≤ _ := by
      rw [show (u - u ^ 3 / 6) - u = -(u ^ 3 / 6) by ring, abs_neg, abs_div,
        abs_pow, abs_of_pos (show (0 : ℝ) < 6 by norm_num)]
      linarith [Real.sin_bound hu, pow_nonneg (abs_nonneg u) 3]

/-- Centering in each coordinate gives zero mean in every real direction. -/
theorem Centered.dot_zero {v : A → D → ℤ} {p : A → ℝ} (hp : Centered v p)
    (x : D → ℝ) : ∑ a, p a * dot x (v a) = 0 := by
  simp only [dot, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  calc
    _ = x i * ∑ a, p a * (v a i : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = 0 := by rw [hp.mean, mul_zero]

/-- A bound on the individual phases gives simultaneous bounds on the wave. -/
theorem Centered.wave_bounds {v : A → D → ℤ} {p : A → ℝ} (hp : Centered v p)
    (x : D → ℝ) {b : ℝ} (hb : b ≤ 1) (h : ∀ a, |dot x (v a)| ≤ b) :
    ‖wave v p x‖ ≤ 1 ∧ 1 - b ^ 2 ≤ (wave v p x).re ∧ |(wave v p x).im| ≤ b ^ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold wave
    refine (norm_sum_le _ _).trans ?_
    refine le_of_eq (Eq.trans ?_ hp.total)
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [abs_of_pos (hp.pos a)]
  · simp only [wave, Complex.re_sum, Complex.mul_re, Complex.ofReal_im,
      Complex.ofReal_re, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    calc
      _ = ∑ a, p a * (1 - b ^ 2) := by rw [← Finset.sum_mul, hp.total, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (phase_cos (h a) hb) (hp.pos a).le
  · have him : (wave v p x).im = ∑ a, p a * (Real.sin (dot x (v a)) - dot x (v a)) := by
      simp only [wave, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im,
        mul_sub, Finset.sum_sub_distrib, hp.dot_zero x, sub_zero]
    rw [him]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ a, p a * b ^ 3 := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul, abs_of_pos (hp.pos a)]
        exact mul_le_mul_of_nonneg_left (phase_sin (h a) hb) (hp.pos a).le
      _ = _ := by rw [← Finset.sum_mul, hp.total, one_mul]

/-- The same constant works for both errors and every frequency in the box. -/
theorem wave_taylor (v : A → D → ℤ) (p : A → ℝ) (hv : Small v) (hp : Centered v p)
    (R : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ j ∈ grid D (R * t),
      let z := wave v p (angle (t ^ 2) j)
      ‖z‖ ≤ 1 ∧ 1 - C / (t : ℝ) ^ 2 ≤ z.re ∧ |z.im| ≤ C / (t : ℝ) ^ 3 := by
  let B := (Fintype.card D : ℝ) * (2 * Real.pi * R)
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨1 + B ^ 2 + B ^ 3, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop B)] with t ht
  have ht' : (0 : ℝ) < t := hb.trans_lt ht
  intro j hj
  obtain ⟨hn, hr, hi⟩ :=
    hp.wave_bounds _ ((div_le_one ht').mpr ht.le) (phase_bound v hv R t ht' j hj)
  rw [div_pow] at hr hi
  refine ⟨hn, le_trans ?_ hr, le_trans hi ?_⟩
  · gcongr
    linarith [pow_nonneg hb 3]
  · gcongr
    linarith [sq_nonneg B]

end Martin.Saddle
