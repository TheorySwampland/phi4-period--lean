import Martin.Saddle.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Uniform decay of the Fourier modes

The deficit in the squared norm of the characteristic function is a sum of
nonnegative contributions from pairs of steps. Pairing the zero step with a
unit step in a largest coordinate gives a quadratic loss throughout the
sampling box. At square indices, the resulting Gaussian is bounded by a
geometric sequence in the shell number.
-/

namespace Martin.Saddle

variable {A D : Type*} [Fintype A] [Fintype D]

private theorem wave_deficit (v : A → D → ℤ) (p : A → ℝ) (hp : Centered v p) (x : D → ℝ) :
    1 - ‖wave v p x‖ ^ 2 = ∑ a, ∑ b, p a * p b *
      (1 - Real.cos (dot x (v a) - dot x (v b))) := by
  have hre : (wave v p x).re = ∑ a, p a * Real.cos (dot x (v a)) := by
    simp [wave, Complex.mul_re]
  have him : (wave v p x).im = ∑ a, p a * Real.sin (dot x (v a)) := by
    simp [wave, Complex.mul_im]
  have htotal : 1 = ∑ a, ∑ b, p a * p b := by
    rw [← Fintype.sum_mul_sum, hp.total, mul_one]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  conv_lhs => lhs; rw [htotal]
  rw [Fintype.sum_mul_sum, Fintype.sum_mul_sum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Real.cos_sub]
  ring

private theorem pair_deficit (v : A → D → ℤ) (p : A → ℝ) (hp : Centered v p) (x : D → ℝ)
    (a b : A) :
    p a * p b * (1 - Real.cos (dot x (v a) - dot x (v b))) ≤ 1 - ‖wave v p x‖ ^ 2 := by
  rw [wave_deficit v p hp]
  have h (i j : A) : 0 ≤ p i * p j * (1 - Real.cos (dot x (v i) - dot x (v j))) :=
    mul_nonneg (mul_nonneg (hp.pos i).le (hp.pos j).le)
      (sub_nonneg.mpr (Real.cos_le_one _))
  exact (Finset.single_le_sum (fun j _ => h a j) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => h i j)
      (Finset.mem_univ a))

private theorem coordinate_loss {n : ℕ} (hn : 0 < n) {j : D → ℤ} (hj : j ∈ grid D n)
    (i : D) (hi : radius j = (j i).natAbs) :
    2 * ((radius j : ℝ) / (2 * n)) ^ 2 ≤ 1 - Real.cos (angle n j i) := by
  have hπ := Real.pi_pos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : (radius j : ℝ) ≤ n := by exact_mod_cast mem_grid.mp hj
  have habs : |angle n j i| = 2 * Real.pi * (radius j : ℝ) / (2 * n + 1) := by
    rw [angle, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
      abs_of_pos (by positivity : (0 : ℝ) < 2 * n + 1), hi, Nat.cast_natAbs, Int.cast_abs]
  have hbox : |angle n j i| ≤ Real.pi := by
    rw [habs, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hr hπ.le]
  have hscale : (radius j : ℝ) / (2 * n) ≤ |angle n j i| / Real.pi := by
    rw [habs]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg (α := ℝ) (radius j))]
  calc
    _ ≤ 2 * (|angle n j i| / Real.pi) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscale 2) (by norm_num)
    _ = 2 / Real.pi ^ 2 * (angle n j i) ^ 2 := by rw [div_pow, sq_abs]; ring
    _ ≤ _ := by linarith [Real.cos_le_one_sub_mul_cos_sq hbox]

/-- The whole sampling box admits a quadratic bound, including its outer shell. -/
theorem wave_decay (v : A → D → ℤ) (p : A → ℝ) (hv : Rich v) (hp : Centered v p) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ j ∈ grid D n,
      ‖wave v p (angle n j)‖ ≤ Real.exp (-c * ((radius j : ℝ) / n) ^ 2) := by
  obtain ⟨z, hz⟩ := hv.zero
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ p ⟨z, Finset.mem_univ z⟩
  refine ⟨p m * p z / 4, div_pos (mul_pos (hp.pos m) (hp.pos z)) (by norm_num), ?_⟩
  intro n hn j hj
  have hloss : p m * p z * (2 * ((radius j : ℝ) / (2 * n)) ^ 2) ≤
      1 - ‖wave v p (angle n j)‖ ^ 2 := by
    rcases isEmpty_or_nonempty D with hD | hD
    · have hr : radius j = 0 := Finset.sup_eq_bot_of_isEmpty _ _
      simpa only [hr, Nat.cast_zero, zero_div, zero_pow (by decide : 2 ≠ 0),
        mul_zero, sub_self, Real.cos_zero] using pair_deficit v p hp (angle n j) z z
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => (j i).natAbs)
    obtain ⟨a, ha⟩ := hv.pos i
    have h := pair_deficit v p hp (angle n j) a z
    rw [ha, hz, dot_axis, dot_zero, sub_zero] at h
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (hm a (Finset.mem_univ a)) (hp.pos z).le)
      (coordinate_loss hn hj i hi) (by positivity) (mul_pos (hp.pos a) (hp.pos z)).le).trans h
  apply le_trans _ (Real.add_one_le_exp _)
  rw [show (radius j : ℝ) / (2 * n) = ((radius j : ℝ) / n) / 2 by ring] at hloss
  linarith [sq_nonneg (1 - ‖wave v p (angle n j)‖)]

/-- After taking the power t², a shell of width t costs a fixed exponential factor. -/
theorem mode_decay (v : A → D → ℤ) (p : A → ℝ) (hv : Rich v) (hp : Centered v p) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, 0 < t → ∀ j ∈ grid D (t ^ 2),
      |mode v p (t ^ 2) j| ≤ Real.exp (-c * (↑(radius j / t) : ℝ)) := by
  obtain ⟨c, hc, hw⟩ := wave_decay v p hv hp
  refine ⟨c, hc, ?_⟩
  intro t ht j hj
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hw (t ^ 2) (by positivity) j hj) (t ^ 2)).trans ?_
  rw [← Real.exp_natCast_mul, Real.exp_le_exp, Nat.cast_pow]
  calc
    _ = -c * ((radius j : ℝ) / t) ^ 2 := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc.le)
      have hs : (↑(radius j / t) : ℝ) ≤ (↑(radius j / t) : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (radius j / t)
      exact hs.trans (pow_le_pow_left₀ (by positivity) Nat.cast_div_le 2)

end Martin.Saddle
