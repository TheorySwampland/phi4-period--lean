import Martin.Saddle.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Exponential tilting, word by word

The exponential weight of a word depends only on its total displacement.
When that displacement vanishes the weight is one, in every real tilt.
-/

noncomputable section
open scoped Classical

namespace Martin.Saddle

variable {A D : Type*} [Fintype A] [Fintype D]

def displacement (v : A → D → ℤ) {n : ℕ} (w : Fin n → A) : D → ℤ :=
  ∑ i, v (w i)

omit [Fintype A] [Fintype D] in
theorem displacement_bound (v : A → D → ℤ) (hv : Small v) {n : ℕ}
    (w : Fin n → A) (i : D) : (displacement v w i).natAbs ≤ n := by
  rw [displacement, Finset.sum_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hv (w j) i)

theorem moments_words (v : A → D → ℤ) (n : ℕ) :
    moments (poly v) n = ∑ w : Fin n → A, if displacement v w = 0 then (1 : ℚ) else 0 := by
  simp only [moments, ct, poly, Fintype.sum_pow, AddMonoidAlgebra.prod_single,
    Finset.prod_const_one, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, displacement]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : ∑ i, v (w i) = 0 <;> simp only [h, ite_true, ite_false]

omit [Fintype A] in
theorem dot_displacement (v : A → D → ℤ) (x : D → ℝ) {n : ℕ} (w : Fin n → A) :
    dot x (displacement v w) = ∑ i, dot x (v (w i)) := by
  simp only [dot, displacement, Finset.sum_apply, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Removing the tilt normalization gives the exponential generating sum of
all length-n words, evaluated at one angle. -/
theorem wave_power (v : A → D → ℤ) (x θ : D → ℝ) (hx : 0 < value v x) (n : ℕ) :
    (value v x : ℂ) ^ n * wave v (weight v x) θ ^ n =
      ∑ w : Fin n → A, (Real.exp (dot x (displacement v w)) : ℂ) *
        Complex.exp ((dot θ (displacement v w) : ℂ) * Complex.I) := by
  have h (a : A) : (value v x : ℂ) * (weight v x a : ℂ) =
      (Real.exp (dot x (v a)) : ℂ) := by
    rw [← Complex.ofReal_mul, weight, mul_div_cancel₀ _ hx.ne']
  rw [← mul_pow, wave, Finset.mul_sum]
  simp only [← mul_assoc, h]
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib, dot_displacement, dot_displacement, Real.exp_sum,
    Complex.ofReal_prod, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

end Martin.Saddle
