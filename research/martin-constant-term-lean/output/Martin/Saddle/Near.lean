import Martin.Saddle.Taylor
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Positive real parts on a growing box of Fourier modes

On the unit disk each multiplication costs at most one copy of the imaginary
part in the comparison with the real power. After squaring the scale, the
cubic Taylor error therefore costs only a term of order `1 / t`.

The estimates use `Complex.abs_im_le_norm`, `Real.add_one_le_exp` and
`Real.exp_natCast_mul` from mathlib 31ce06ea.
-/

open Filter

namespace Martin.Saddle

/-- The error made by taking the real part before exponentiation. -/
theorem abs_pow_re_sub_re_pow_le {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    |z.re ^ n - (z ^ n).re| ≤ n * |z.im| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi : |(z ^ n).im| ≤ 1 := by
      refine (Complex.abs_im_le_norm _).trans ?_
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hz
    calc
      _ = |(z.re ^ n - (z ^ n).re) * z.re + (z ^ n).im * z.im| := by
        rw [pow_succ, pow_succ, Complex.mul_re, sub_mul, sub_sub_eq_add_sub, sub_add_eq_add_sub]
      _ ≤ _ := abs_add_le _ _
      _ ≤ (n * |z.im|) * 1 + 1 * |z.im| := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul ih ((Complex.abs_re_le_norm _).trans hz)
          (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_right hi (abs_nonneg _))
      _ = _ := by rw [Nat.cast_succ, add_mul, mul_one]

/-- A lower bound independent of the exponent, up to the accumulated
imaginary part. The reciprocal tangent bound gives `exp (-2x) ≤ 1 - x`
on the interval `[0, 1/2]`. -/
theorem re_pow_lower {z : ℂ} {C : ℝ} {n : ℕ} (hz : ‖z‖ ≤ 1) (hC : 0 < C)
    (hn : 2 * C ≤ (n : ℝ)) (hr : 1 - C / n ≤ z.re) :
    Real.exp (-(2 * C)) - n * |z.im| ≤ (z ^ n).re := by
  have hn' : 0 < (n : ℝ) := by linarith
  have hx : C / n ≤ (1 : ℝ) / 2 := (div_le_iff₀ hn').mpr (by linarith)
  have hx0 : 0 ≤ C / (n : ℝ) := by positivity
  have hbase : Real.exp (-(2 * (C / n))) ≤ z.re := by
    refine le_trans ?_ hr
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    calc
      1 ≤ (1 - C / n) * (2 * (C / n) + 1) := by
        nlinarith only [mul_nonneg hx0 (sub_nonneg.mpr hx)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hbase n
  rw [← Real.exp_natCast_mul, show (n : ℝ) * (-(2 * (C / n))) = -(2 * C) by
    field_simp] at hpow
  linarith only [hpow, (abs_le.mp (abs_pow_re_sub_re_pow_le hz n)).2]

/-- Uniform positivity for a quadratic real error and a cubic imaginary error. -/
theorem re_pow_sq_lower {C : ℝ} (hC : 0 < C) :
    ∀ᶠ t : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - C / (t : ℝ) ^ 2 ≤ z.re →
      |z.im| ≤ C / (t : ℝ) ^ 3 → Real.exp (-(2 * C)) / 2 ≤ (z ^ (t ^ 2)).re := by
  have hb : 0 < Real.exp (-(2 * C)) / 2 := by positivity
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).natCast_atTop,
    (eventually_ge_atTop (2 * C)).natCast_atTop,
    (eventually_ge_atTop (C / (Real.exp (-(2 * C)) / 2))).natCast_atTop] with t ht htC htE
  intro z hz hr hi
  have ht0 : 0 < (t : ℝ) := lt_of_lt_of_le zero_lt_one ht
  have h2 : 2 * C ≤ ((t ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact htC.trans (le_self_pow₀ ht (by decide))
  rw [← Nat.cast_pow] at hr
  refine le_trans ?_ (re_pow_lower hz hC h2 hr)
  have he : ((t ^ 2 : ℕ) : ℝ) * |z.im| ≤ Real.exp (-(2 * C)) / 2 := calc
    _ ≤ (t : ℝ) ^ 2 * (C / (t : ℝ) ^ 3) := by
      rw [Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)
    _ = C / t := by field_simp
    _ ≤ _ := (div_le_comm₀ ht0 hb).mpr htE
  linarith only [he]

/-- For each fixed box multiplier, all the modes in the growing box have
a common positive lower bound for sufficiently large square indices. -/
theorem mode_near {A D : Type*} [Fintype A] [Fintype D] (v : A → D → ℤ) (p : A → ℝ)
    (hv : Small v) (hp : Centered v p) (R : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t : ℕ in atTop, ∀ j ∈ grid D (R * t), b ≤ mode v p (t ^ 2) j := by
  obtain ⟨C, hC, hw⟩ := wave_taylor v p hv hp R
  refine ⟨Real.exp (-(2 * C)) / 2, by positivity, ?_⟩
  filter_upwards [hw, re_pow_sq_lower hC] with t ht hl
  intro j hj
  obtain ⟨hz, hr, hi⟩ := ht j hj
  exact hl _ hz hr hi

end Martin.Saddle
