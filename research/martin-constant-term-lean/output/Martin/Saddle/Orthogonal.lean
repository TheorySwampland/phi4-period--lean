import Martin.Saddle.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Orthogonality on the finite sampling box

Each frequency is summed over a complete period, shifted to be centred at
zero. A nonzero frequency below the period in absolute value has a vanishing
geometric sum, and a single such coordinate kills the product.
-/

noncomputable section
open scoped Classical

namespace Martin.Saddle

private def increment (n : ℕ) (k : ℤ) : ℂ :=
  (k : ℂ) / ((2 * n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I)

private theorem sum_interval_zero (n : ℕ) (k : ℤ) (hk : k ≠ 0)
    (hlt : k.natAbs < 2 * n + 1) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n, Complex.exp (j * increment n k) = 0 := by
  have hn : ((2 * n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne : Complex.exp (increment n k) ≠ 1 := by
    intro he
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he
    unfold increment at hm
    have h := (div_eq_iff hn).mp (mul_right_cancel₀ Complex.two_pi_I_ne_zero hm)
    have heq : k = m * ((2 * n + 1 : ℕ) : ℤ) := by exact_mod_cast h
    have hd : ((2 * n + 1 : ℕ) : ℤ) ∣ k := ⟨m, heq.trans (mul_comm ..)⟩
    exact hk (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      (by simpa only [Int.natAbs_natCast] using hlt))
  have hp : Complex.exp (increment n k) ^ (2 * n + 1) = 1 := by
    rw [← Complex.exp_natCast_mul, increment, ← mul_assoc, mul_div_cancel₀ _ hn,
      Complex.exp_int_mul_two_pi_mul_I]
  calc
    _ = Complex.exp (-(n : ℂ) * increment n k) *
        ∑ j ∈ Finset.range (2 * n + 1), Complex.exp (increment n k) ^ j := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun j _ => (j : ℤ) - n) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]
        omega
      · intro i _ j _ hij
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        refine ⟨(j + n).toNat, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _
        rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
    _ = 0 := by rw [geom_sum_eq hne, hp, sub_self, zero_div, mul_zero]

/-- Summing the character of a frequency in the support box of the n-th
power detects exactly the zero frequency, with weight the grid size. -/
theorem grid_orthogonality {D : Type*} [Fintype D] (n : ℕ) (u : D → ℤ)
    (hu : ∀ i, (u i).natAbs ≤ n) :
    (∑ j ∈ grid D n, Complex.exp ((dot (angle n j) u : ℂ) * Complex.I)) =
      if u = 0 then (((2 * (n : ℝ) + 1) ^ Fintype.card D : ℝ) : ℂ) else 0 := by
  by_cases hzero : u = 0
  · subst u
    simp [card_grid]
  rw [ite_eq_right hzero]
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hzero
  let f (a : D) (j : ℤ) := Complex.exp (j * increment n (u a))
  have hterm (j : D → ℤ) :
      Complex.exp ((dot (angle n j) u : ℂ) * Complex.I) = ∏ a, f a (j a) := by
    rw [dot, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro a _
    unfold f increment angle
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  rw [grid, Finset.sum_prod_piFinset]
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (sum_interval_zero n (u i) hi (by
      have := hu i
      omega))

end Martin.Saddle
