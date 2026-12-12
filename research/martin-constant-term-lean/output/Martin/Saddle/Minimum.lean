import Martin.Saddle.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The positive minimum in logarithmic coordinates

The signed axis steps bound the coordinates on each sublevel set. At the
minimum the coordinate derivatives vanish, and dividing them by the value
of the polynomial gives the means of the tilted distribution.
-/

noncomputable section

namespace Martin.Saddle

variable {A D : Type*} [Fintype A] [Fintype D] (v : A → D → ℤ)

private theorem term_le_value (x : D → ℝ) (a : A) :
    Real.exp (dot x (v a)) ≤ value v x :=
  Finset.single_le_sum (f := fun b => Real.exp (dot x (v b)))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ a)

theorem value_pos (h : Rich v) (x : D → ℝ) : 0 < value v x := by
  obtain ⟨a, _⟩ := h.zero
  exact (Real.exp_pos _).trans_le (term_le_value v x a)

theorem continuous_value : Continuous (value v) := by
  unfold value dot
  exact continuous_finsetSum _ fun _ _ =>
    (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const).rexp

/-- On each sublevel set both signs of every coordinate are bounded. -/
theorem coord_bound (h : Rich v) (x : D → ℝ) (i : D) : |x i| ≤ value v x := by
  have hd (a : A) : dot x (v a) ≤ value v x :=
    (lt_add_one _).le.trans ((Real.add_one_le_exp _).trans (term_le_value v x a))
  obtain ⟨a, ha⟩ := h.pos i
  obtain ⟨b, hb⟩ := h.neg i
  refine abs_le.mpr ⟨neg_le.mp ?_, ?_⟩
  · simpa only [hb, dot_neg, dot_axis] using hd b
  · simpa only [ha, dot_axis] using hd a

/-- The polynomial attains its global minimum on the positive real torus,
parametrised by real logarithms. The domain may have dimension zero. -/
theorem exists_minimum (h : Rich v) : ∃ x : D → ℝ, ∀ y, value v x ≤ value v y := by
  let R := value v 0
  let box := Set.Icc (fun _ : D => -R) (fun _ : D => R)
  have hmem (x : D → ℝ) (hx : value v x ≤ R) : x ∈ box :=
    ⟨fun i => (abs_le.mp ((coord_bound v h x i).trans hx)).1,
     fun i => (abs_le.mp ((coord_bound v h x i).trans hx)).2⟩
  have hzero := hmem 0 le_rfl
  obtain ⟨x, _, hx⟩ := (show IsCompact box from isCompact_Icc).exists_isMinOn
    ⟨0, hzero⟩ (continuous_value v).continuousOn
  refine ⟨x, fun y => ?_⟩
  rcases le_total (value v y) R with hy | hy
  · exact hx (hmem y hy)
  · exact (hx hzero).trans hy

/-- At any global minimum the exponential weights give a centered distribution. -/
theorem centered_of_minimum (h : Rich v) (x : D → ℝ)
    (hx : ∀ y, value v x ≤ value v y) : Centered v (weight v x) := by
  have hp := value_pos v h x
  refine ⟨fun _ => div_pos (Real.exp_pos _) hp, ?_, ?_⟩
  · unfold weight
    rw [← Finset.sum_div]
    exact div_self hp.ne'
  intro i
  classical
  let f (t : ℝ) := ∑ a, Real.exp (dot x (v a) + t * (v a i : ℝ))
  have hmin : IsLocalMin f 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    have hshift (u : D → ℤ) :
        dot (fun j => x j + if j = i then t else 0) u = dot x u + t * (u i : ℝ) := by
      simp [dot, add_mul, ite_mul, Finset.sum_add_distrib]
    simpa only [f, zero_mul, add_zero, value, hshift] using
      hx (fun j => x j + if j = i then t else 0)
  have hd : HasDerivAt f (∑ a, Real.exp (dot x (v a)) * (v a i : ℝ)) 0 := by
    refine HasDerivAt.fun_sum (A := fun a t => Real.exp (dot x (v a) + t * (v a i : ℝ)))
      (A' := fun a => Real.exp (dot x (v a)) * (v a i : ℝ)) ?_
    intro a _
    simpa only [zero_mul, add_zero, one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (v a i : ℝ)).const_add (dot x (v a))).exp
  simp only [weight, div_mul_eq_mul_div, ← Finset.sum_div, hmin.hasDerivAt_eq_zero hd, zero_div]

/-- The positive axis steps separate points, giving strict convexity. -/
theorem strictConvexOn_value (h : Rich v) : StrictConvexOn ℝ Set.univ (value v) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have hlin (u : D → ℤ) : dot (a • x + b • y) u = a * dot x u + b * dot y u := by
    simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum]
  simp only [value, hlin, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro q _
    exact convexOn_exp.2 (Set.mem_univ (dot x (v q))) (Set.mem_univ (dot y (v q)))
      ha.le hb.le hab
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    obtain ⟨q, hq⟩ := h.pos i
    have hne : dot x (v q) ≠ dot y (v q) := by simpa only [hq, dot_axis] using hi
    exact ⟨q, Finset.mem_univ _, strictConvexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _)
      hne ha hb hab⟩

theorem exists_unique_minimum (h : Rich v) : ∃! x : D → ℝ, ∀ y, value v x ≤ value v y := by
  obtain ⟨x, hx⟩ := exists_minimum v h
  refine ⟨x, hx, fun y hy => ?_⟩
  exact (strictConvexOn_value v h).eq_of_isMinOn
    (isMinOn_iff.mpr fun z _ => hy z) (isMinOn_iff.mpr fun z _ => hx z)
    (Set.mem_univ _) (Set.mem_univ _)

end Martin.Saddle
