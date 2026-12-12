import Martin.Saddle.Near
import Martin.Saddle.Decay
import Martin.Saddle.Shell

/-!
# Two-sided bounds on the finite Fourier sum

The innermost box contributes at least b times t^d. Choose a larger fixed
multiple of the box so the tail costs at most half of this. The intervening
annulus eventually contributes a nonnegative amount. This order of choices
avoids comparing the small lower bound for the larger box with its own tail.
-/

open Filter
open scoped Classical Topology

namespace Martin.Saddle

variable {A D : Type*} [Fintype A] [Fintype D]

private theorem box_lower {t R : ℕ} (hR : 1 ≤ R) {b : ℝ} (hb : 0 < b)
    (u : (D → ℤ) → ℝ) (hi : ∀ j ∈ grid D t, b ≤ u j)
    (hm : ∀ j ∈ grid D (R * t), 0 ≤ u j) :
    b * (t : ℝ) ^ Fintype.card D ≤ ∑ j ∈ grid D (R * t), u j := by
  have hsub : grid D t ⊆ grid D (R * t) := fun _ hj =>
    mem_grid.mpr ((mem_grid.mp hj).trans (Nat.le_mul_of_pos_left _ hR))
  calc
    _ ≤ b * ((grid D t).card : ℝ) := by
      rw [card_grid]
      apply mul_le_mul_of_nonneg_left _ hb.le
      exact_mod_cast Nat.pow_le_pow_left (show t ≤ 2 * t + 1 by omega) _
    _ = ∑ _j ∈ grid D t, b := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ grid D t, u j := Finset.sum_le_sum hi
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => hm j hj

/-- Order t^d of the unnormalised Fourier sum on the grid for n=t². -/
theorem sum_bounds (v : A → D → ℤ) (p : A → ℝ)
    (hs : Small v) (hv : Rich v) (hp : Centered v p) :
    ∃ L B : ℝ, 0 < L ∧ 0 < B ∧ ∀ᶠ t : ℕ in atTop,
      L * (t : ℝ) ^ Fintype.card D ≤ ∑ j ∈ grid D (t ^ 2), mode v p (t ^ 2) j ∧
      (∑ j ∈ grid D (t ^ 2), mode v p (t ^ 2) j) ≤ B * (t : ℝ) ^ Fintype.card D := by
  obtain ⟨c, hc, hdec⟩ := mode_decay v p hv hp
  obtain ⟨T, hT, htail⟩ := shell_bound D c hc
  obtain ⟨b, hb, hinner⟩ := mode_near v p hs hp 1
  obtain ⟨R, hR, hsmall⟩ := ((eventually_ge_atTop 1).and
    (hT.eventually (gt_mem_nhds (half_pos hb)))).exists
  obtain ⟨b', hb', hmiddle⟩ := mode_near v p hs hp R
  refine ⟨b / 2, |T 0| + 1, half_pos hb, by positivity, ?_⟩
  filter_upwards [hinner, hmiddle, eventually_ge_atTop R] with t hi hm ht
  have ht' : 0 < t := hR.trans ht
  let u := mode v p (t ^ 2)
  let s := grid D (t ^ 2)
  let a := grid D (R * t)
  have has : a ⊆ s := by
    intro j hj
    apply mem_grid.mpr
    rw [sq]
    exact (mem_grid.mp hj).trans (Nat.mul_le_mul_right t ht)
  have mid : b * (t : ℝ) ^ Fintype.card D ≤ ∑ j ∈ a, u j := by
    rw [one_mul] at hi
    exact box_lower hR hb u hi (fun j hj => hb'.le.trans (hm j hj))
  have tail : |∑ j ∈ s \ a, u j| ≤ T R * (t : ℝ) ^ Fintype.card D := by
    refine htail t ht' R _ u (fun j hj => ?_) fun j hj => hdec t ht' j (Finset.mem_sdiff.mp hj).1
    have ho : ¬radius j ≤ R * t := fun h => (Finset.mem_sdiff.mp hj).2 (mem_grid.mpr h)
    exact (Nat.le_div_iff_mul_le ht').mpr (le_of_not_ge ho)
  constructor
  · have hlo := (abs_le.mp tail).1
    have hu := mul_le_mul_of_nonneg_right hsmall.le (pow_nonneg (Nat.cast_nonneg t) (Fintype.card D))
    change b / 2 * (t : ℝ) ^ Fintype.card D ≤ ∑ j ∈ s, u j
    rw [← Finset.sum_sdiff has]
    linarith
  · have hu := htail t ht' 0 s u (fun _ _ => Nat.zero_le _) (hdec t ht')
    refine (le_abs_self _).trans (hu.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)

end Martin.Saddle
