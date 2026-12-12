import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.Ring.Rat

/-! Finitely supported rational sums of Laurent monomials in a coordinate lattice. -/
noncomputable section

namespace Martin

/-- Exponents are integer vectors. Finite coordinate sets may vary with the summand. -/
abbrev Laurent (σ : Type*) := AddMonoidAlgebra ℚ (σ → ℤ)

variable {σ : Type*}

/-- The constant coefficient. -/
def ct (f : Laurent σ) : ℚ := f.coeff 0

/-- The whole sequence, starting at the zeroth power. -/
def moments (f : Laurent σ) (n : ℕ) : ℚ := ct (f ^ n)

@[simp] theorem moments_zero (f : Laurent σ) : moments f 0 = 1 := by
  classical
  simp [moments, ct, AddMonoidAlgebra.one_def]

end Martin
