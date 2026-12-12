import Martin.Saddle.Basic
import Martin.Chart
import Martin.Digit

/-!
# The step model of a Symanzik chart

Letters are ordered pairs of spanning trees. Distinct pairs may give the same
exponent vector and then contribute separate summands with the same weight.
-/

noncomputable section
open ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Classical

namespace Martin.Saddle

theorem value_eq_torusEval {A D : Type*} [Fintype A] [Fintype D]
    (s : A → D → ℤ) (x : D → ℝ) :
    value s x =
      torusEval (fun i => Real.exp (x i)) (fun i => (Real.exp_pos (x i)).ne') (poly s) := by
  rw [value, poly, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [torusEval_single, Rat.cast_one, one_mul, dot, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => Real.exp_mul_intCast _ _

variable {V E : Type*} [Finite V]

/-- The net exponents of a tree pair, restricted to the free edges. -/
def steps (H : Graph V E) (e : H.edgeSet) (T : Fin (2 * 1) → Tree H) :
    FreeEdge H e → ℤ := restrictExponent H e (tupleExponent T)

theorem small_steps (H : Graph V E) (e : H.edgeSet) : Small (steps H e) :=
  fun T i => tupleExponent_bound T i.val

variable [Fintype E]

theorem poly_steps (H : Graph V E) (e : H.edgeSet) :
    poly (steps H e) = phiChart H e := by
  rw [phiChart, ← pow_one (phi H), phi_pow, map_sum]
  simp only [chartHom_single, poly, steps]

theorem value_steps (H : Graph V E) (e : H.edgeSet) (x : FreeEdge H e → ℝ) :
    value (steps H e) x =
      torusEval (fun i => Real.exp (x i)) (fun i => (Real.exp_pos (x i)).ne') (phiChart H e) := by
  rw [value_eq_torusEval, poly_steps]

/-- Pointwise formula with the polynomial from Atlas #25, in log coordinates. -/
theorem value_steps_symanzik (H : Graph V E) (e : H.edgeSet) (x : FreeEdge H e → ℝ) :
    value (steps H e) x =
      symanzik H (chartParameter H e (fun i => Real.exp (x i))) ^ 2 / ∏ i, Real.exp (x i) := by
  rw [value_steps, torusEval_phiChart]

end Martin.Saddle
