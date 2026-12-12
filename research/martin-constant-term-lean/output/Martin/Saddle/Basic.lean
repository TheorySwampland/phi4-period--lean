import Martin.Laurent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval

/-!
# A finite step model for a Laurent polynomial

Repeated monomials are separate steps. The chart of a primitive graph has a
zero step and both signs of every coordinate vector. We use a finite Fourier
sum rather than an integral on the torus. The sampling box has side 2n+1,
large enough to isolate the constant term of the n-th power.
-/

noncomputable section
open Filter
open scoped Classical

namespace Martin.Saddle

variable {A D : Type*}

/-- A positive unit step. -/
def axis (i j : D) : ℤ := if j = i then 1 else 0

/-- A zero step and the signed coordinate steps all occur. -/
structure Rich (v : A → D → ℤ) : Prop where
  zero : ∃ a, v a = 0
  pos : ∀ i, ∃ a, v a = axis i
  neg : ∀ i, ∃ a, v a = -axis i

def Small (v : A → D → ℤ) : Prop := ∀ a i, (v a i).natAbs ≤ 1

variable [Fintype D]

def dot (x : D → ℝ) (u : D → ℤ) : ℝ := ∑ i, x i * (u i : ℝ)

@[simp] theorem dot_axis (x : D → ℝ) (i : D) : dot x (axis i) = x i := by
  simp [dot, axis]

@[simp] theorem dot_zero (x : D → ℝ) : dot x (0 : D → ℤ) = 0 := by simp [dot]

theorem dot_add (x : D → ℝ) (u v : D → ℤ) : dot x (u + v) = dot x u + dot x v := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_neg (x : D → ℝ) (u : D → ℤ) : dot x (-u) = -dot x u := by
  simp [dot, Finset.sum_neg_distrib]

def radius (j : D → ℤ) : ℕ := Finset.univ.sup fun i => (j i).natAbs

theorem coord_le (j : D → ℤ) (i : D) : (j i).natAbs ≤ radius j :=
  Finset.le_sup (f := fun i => (j i).natAbs) (Finset.mem_univ i)

def grid (D : Type*) [Fintype D] (n : ℕ) : Finset (D → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

theorem mem_grid {j : D → ℤ} {n : ℕ} : j ∈ grid D n ↔ radius j ≤ n := by
  simp only [grid, Fintype.mem_piFinset, Finset.mem_Icc, radius, Finset.sup_le_iff,
    Finset.mem_univ, forall_const]
  exact forall_congr' fun _ => by omega

theorem card_grid (D : Type*) [Fintype D] (n : ℕ) :
    (grid D n).card = (2 * n + 1) ^ Fintype.card D := by
  simp only [grid, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ]
  congr 1
  omega

def angle (n : ℕ) (j : D → ℤ) (i : D) : ℝ :=
  2 * Real.pi * (j i : ℝ) / (2 * (n : ℝ) + 1)

variable [Fintype A]

/-- The Laurent polynomial whose letters are the individual terms. -/
def poly (v : A → D → ℤ) : Laurent D :=
  ∑ a, AddMonoidAlgebra.single (v a) 1

/-- Value in real logarithmic coordinates. -/
def value (v : A → D → ℤ) (x : D → ℝ) : ℝ := ∑ a, Real.exp (dot x (v a))

def weight (v : A → D → ℤ) (x : D → ℝ) (a : A) : ℝ :=
  Real.exp (dot x (v a)) / value v x

/-- A centered, everywhere positive probability on the alphabet. -/
structure Centered (v : A → D → ℤ) (p : A → ℝ) : Prop where
  pos : ∀ a, 0 < p a
  total : ∑ a, p a = 1
  mean : ∀ i, ∑ a, p a * (v a i : ℝ) = 0

/-- The characteristic function. -/
def wave (v : A → D → ℤ) (p : A → ℝ) (x : D → ℝ) : ℂ :=
  ∑ a, (p a : ℂ) * Complex.exp ((dot x (v a) : ℂ) * Complex.I)

def mode (v : A → D → ℤ) (p : A → ℝ) (n : ℕ) (j : D → ℤ) : ℝ :=
  (wave v p (angle n j) ^ n).re

/-- Two-sided bounds at square indices, sufficient to identify both the
exponential base and the power of the index. -/
def Scale (a : ℕ → ℚ) (c : ℝ) (d : ℕ) : Prop :=
  0 < c ∧ ∃ L B : ℝ, 0 < L ∧ 0 < B ∧ ∀ᶠ t : ℕ in atTop,
    L * c ^ (t ^ 2) ≤ (t : ℝ) ^ d * (a (t ^ 2) : ℝ) ∧
    (t : ℝ) ^ d * (a (t ^ 2) : ℝ) ≤ B * c ^ (t ^ 2)

end Martin.Saddle
