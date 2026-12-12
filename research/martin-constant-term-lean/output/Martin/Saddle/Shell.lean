import Martin.Saddle.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Uniform tails of lattice sums

Group the lattice points by the integer quotient of the radius by the
scale. An enclosing box for each shell contributes a power of the scale,
leaving a summable polynomial times an exponential independent of the scale.
-/

noncomputable section
open Filter
open scoped Classical Topology

namespace Martin.Saddle

private def majorant (d : ℕ) (c : ℝ) (m : ℕ) : ℝ :=
  (3 * (↑(m + 1) : ℝ)) ^ d * Real.exp (-c * m)

private theorem summable_majorant (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (majorant d c) := by
  have h := (Real.summable_pow_mul_exp_neg_nat_mul d hc).mul_left ((3 : ℝ) ^ d * Real.exp c)
  refine ((summable_nat_add_iff 1).mpr h).congr fun m => ?_
  have he : c + -c * (↑(m + 1) : ℝ) = -c * (m : ℝ) := by push_cast; ring
  dsimp [majorant]
  rw [mul_pow, mul_mul_mul_comm, ← Real.exp_add, he]

section Shell

variable {D : Type*} [Fintype D]

/-- An arbitrary subset of the shell is contained in the closed box of
radius `(m+1)t`. The slack in the side length absorbs the extra grid point. -/
theorem shell_card {t : ℕ} (ht : 0 < t) (m : ℕ) (s : Finset (D → ℤ))
    (hs : ∀ j ∈ s, radius j / t = m) :
    s.card ≤ (3 * (m + 1) * t) ^ Fintype.card D := by
  have hsub : s ⊆ grid D ((m + 1) * t) := by
    intro j hj
    apply mem_grid.mpr
    exact ((Nat.div_lt_iff_lt_mul ht).mp (by rw [hs j hj]; exact Nat.lt_succ_self _)).le
  refine (Finset.card_le_card hsub).trans ?_
  rw [card_grid]
  apply Nat.pow_le_pow_left
  rw [Nat.mul_assoc 3]
  have hpos : 0 < (m + 1) * t := Nat.mul_pos (Nat.succ_pos m) ht
  omega

private theorem shell_sum {t : ℕ} (ht : 0 < t) (c : ℝ) (m : ℕ) (s : Finset (D → ℤ))
    (u : (D → ℤ) → ℝ) (hs : ∀ j ∈ s, radius j / t = m)
    (hu : ∀ j ∈ s, |u j| ≤ Real.exp (-c * (↑m : ℝ))) :
    ∑ j ∈ s, |u j| ≤ majorant (Fintype.card D) c m * (t : ℝ) ^ Fintype.card D := by
  calc
    _ ≤ ∑ _j ∈ s, Real.exp (-c * (↑m : ℝ)) := Finset.sum_le_sum hu
    _ = (s.card : ℝ) * Real.exp (-c * (↑m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (↑(m + 1) : ℝ) * t) ^ Fintype.card D * Real.exp (-c * (↑m : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact_mod_cast shell_card ht m s hs
    _ = majorant (Fintype.card D) c m * (t : ℝ) ^ Fintype.card D := by
      rw [majorant, mul_pow, mul_right_comm]

end Shell

/-- All finite subsets outside radius `R * t` satisfy one tail estimate,
uniformly in the positive scale `t` and in the summand. -/
theorem shell_bound (D : Type*) [Fintype D] (c : ℝ) (hc : 0 < c) :
    ∃ B : ℕ → ℝ, Tendsto B atTop (𝓝 0) ∧
      ∀ (t : ℕ), 0 < t → ∀ (R : ℕ) (s : Finset (D → ℤ)) (u : (D → ℤ) → ℝ),
        (∀ j ∈ s, R ≤ radius j / t) →
        (∀ j ∈ s, |u j| ≤ Real.exp (-c * (↑(radius j / t) : ℝ))) →
        |∑ j ∈ s, u j| ≤ B R * (t : ℝ) ^ Fintype.card D := by
  let d := Fintype.card D
  let a := majorant d c
  refine ⟨fun R => ∑' k : ℕ, a (k + R), tendsto_sum_nat_add a, ?_⟩
  intro t ht R s u hR hu
  let q (j : D → ℤ) := radius j / t - R
  have hmem : ∀ j ∈ s, q j ∈ s.image q := fun _ hj => Finset.mem_image_of_mem q hj
  calc
    _ ≤ ∑ j ∈ s, |u j| := Finset.abs_sum_le_sum_abs u s
    _ = ∑ k ∈ s.image q, ∑ j ∈ s with q j = k, |u j| :=
      (Finset.sum_fiberwise_of_maps_to hmem (fun j => |u j|)).symm
    _ ≤ ∑ k ∈ s.image q, a (k + R) * (t : ℝ) ^ d := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hs (j) (hj : j ∈ s.filter fun x => q x = k) : radius j / t = k + R := by
        obtain ⟨hjs, heq⟩ := Finset.mem_filter.mp hj
        rw [← heq]
        exact (Nat.sub_add_cancel (hR j hjs)).symm
      exact shell_sum ht c (k + R) _ u hs fun j hj => by
        rw [← hs j hj]
        exact hu j (Finset.mem_filter.mp hj).1
    _ ≤ (∑' k : ℕ, a (k + R)) * (t : ℝ) ^ d := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
      have ha : Summable (fun k => a (k + R)) :=
        (summable_nat_add_iff R).mpr (summable_majorant d hc)
      exact ha.sum_le_tsum _ (fun _ _ => by dsimp [a, majorant]; positivity)

end Martin.Saddle
