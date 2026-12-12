import Martin.Saddle.Expansion
import Martin.Saddle.Orthogonal
import Mathlib.Analysis.Complex.Basic

/-!
# Finite Fourier extraction at an arbitrary real tilt

One grid suffices for every displacement of a length-n word. In particular,
there is no convergence hypothesis on a generating series or a torus integral.
-/

noncomputable section

namespace Martin.Saddle

variable {A D : Type*} [Fintype A] [Fintype D]

private theorem fourier_words (v : A → D → ℤ) (hs : Small v) (x : D → ℝ)
    (hx : 0 < value v x) (n : ℕ) :
    (value v x : ℂ) ^ n * ∑ j ∈ grid D n, wave v (weight v x) (angle n j) ^ n =
      (((2 * (n : ℝ) + 1) ^ Fintype.card D : ℝ) : ℂ) * (moments (poly v) n : ℂ) := by
  rw [Finset.mul_sum]
  simp_rw [wave_power v x _ hx]
  rw [Finset.sum_comm, moments_words, Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.mul_sum, grid_orthogonality n _ (displacement_bound v hs w)]
  by_cases h : displacement v w = 0 <;> simp [h]

theorem fourier_extraction (v : A → D → ℤ) (hs : Small v) (x : D → ℝ)
    (hx : 0 < value v x) (n : ℕ) :
    value v x ^ n * ∑ j ∈ grid D n, mode v (weight v x) n j =
      (2 * (n : ℝ) + 1) ^ Fintype.card D * (moments (poly v) n : ℝ) := by
  have h := congrArg Complex.re (fourier_words v hs x hx n)
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h
  have hsum (s : Finset (D → ℤ)) (f : (D → ℤ) → ℂ) :
      (∑ j ∈ s, f j).re = ∑ j ∈ s, (f j).re :=
    map_sum Complex.reCLM _ _
  rw [hsum, ← Complex.ofReal_ratCast, Complex.ofReal_re] at h
  exact h

end Martin.Saddle
