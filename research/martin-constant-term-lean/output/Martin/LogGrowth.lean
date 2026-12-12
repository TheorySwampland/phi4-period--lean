import Martin.Growth
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Logarithmic growth of the raw Martin sequence

The factorial bounds imply a two-sided estimate on the normalized logarithm.
The error on each side tends to zero like the reciprocal of the logarithm.
This uses no comparison of periods.
-/

open Filter ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Topology

namespace Martin

private theorem log_ratio_bound {r k t x : ℕ} (hr : 1 < r)
    (hl : r.factorial ^ k ≤ x) (hu : x ≤ r.factorial ^ k * t ^ (2 * r)) :
    (k : ℝ) - k / Real.log r ≤ Real.log x / ((r : ℝ) * Real.log r) ∧
    Real.log x / ((r : ℝ) * Real.log r) ≤ (k : ℝ) + (2 * Real.log t) / Real.log r := by
  have hr' : 1 < (r : ℝ) := by exact_mod_cast hr
  have hlog := Real.log_pos hr'
  have hden := mul_pos (zero_lt_one.trans hr') hlog
  have cancel (c : ℝ) : c / Real.log r * ((r : ℝ) * Real.log r) = c * r := by
    rw [mul_comm (r : ℝ), ← mul_assoc, div_mul_cancel₀ _ hlog.ne']
  have hfac : 0 < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hk := pow_pos hfac k
  have hl' : (r.factorial : ℝ) ^ k ≤ x := by exact_mod_cast hl
  have hu' : (x : ℝ) ≤ (r.factorial : ℝ) ^ k * (t : ℝ) ^ (2 * r) := by exact_mod_cast hu
  have hx := hk.trans_le hl'
  constructor
  · have hst : (r : ℝ) * Real.log r - r ≤ Real.log r.factorial := by
      have hp : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
      linarith [Stirling.le_log_factorial_stirling (show r ≠ 0 by omega)]
    rw [le_div_iff₀ hden, sub_mul, cancel, ← mul_sub]
    refine (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg k)).trans ?_
    rw [← Real.log_pow]
    exact Real.log_le_log hk hl'
  · have ht := pos_of_mul_pos_right (hx.trans_le hu') hk.le
    have hpow : Real.log r.factorial ≤ (r : ℝ) * Real.log r := by
      rw [← Real.log_pow]
      exact Real.log_le_log hfac (by exact_mod_cast Nat.factorial_le_pow r)
    rw [div_le_iff₀ hden, add_mul, cancel]
    refine (Real.log_le_log hx hu').trans ?_
    rw [Real.log_mul hk.ne' ht.ne', Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat,
      mul_right_comm (2 : ℝ) (r : ℝ)]
    exact add_le_add (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg k)) le_rfl

/-- A factorial power with a multiplicative error between one and an exponential
has the same leading logarithmic growth as the factorial power. -/
theorem log_growth_of_factorial_bounds (u : ℕ → ℕ) (k t : ℕ)
    (hl : ∀ r, r.factorial ^ k ≤ u r) (hu : ∀ r, u r ≤ r.factorial ^ k * t ^ (2 * r)) :
    Tendsto (fun r : ℕ => Real.log (u r) / ((r : ℝ) * Real.log r)) atTop (𝓝 (k : ℝ)) := by
  have ht : Tendsto (fun r : ℕ => Real.log r) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun r : ℕ => (k : ℝ) - k / Real.log r) atTop (𝓝 (k : ℝ)) := by
    simpa using (ht.const_div_atTop k).const_sub (k : ℝ)
  have hupp : Tendsto (fun r : ℕ => (k : ℝ) + (2 * Real.log t) / Real.log r) atTop
      (𝓝 (k : ℝ)) := by
    simpa using (ht.const_div_atTop (2 * Real.log t)).const_add (k : ℝ)
  exact hlow.squeeze' hupp
    ((eventually_gt_atTop 1).mono fun r hr => (log_ratio_bound hr (hl r) (hu r)).1)
    ((eventually_gt_atTop 1).mono fun r hr => (log_ratio_bound hr (hl r) (hu r)).2)

/-- For every primitive completion and every choice of deleted vertex, the
normalized logarithm of the original Atlas Martin term tends to 2|V| − 6. -/
theorem martin_log_growth {V E : Type*} [Finite V] [Finite E]
    (G : Graph V E) (hG : IsPrimitiveCompletion G) (v : G.vertexSet) :
    Tendsto (fun r : ℕ =>
      Real.log (martinTerm (G.deleteVerts {v.val}) r) / ((r : ℝ) * Real.log r))
      atTop (𝓝 (2 * (G.vertexSet.ncard : ℝ) - 6)) := by
  have h := log_growth_of_factorial_bounds _ _ _ (factorial_pow_le_martinTerm G hG v)
    (martinTerm_le_factorial_pow_mul G hG v)
  have he : ((2 * (G.vertexSet.ncard - 3) : ℕ) : ℝ) = 2 * (G.vertexSet.ncard : ℝ) - 6 := by
    rw [Nat.cast_mul, Nat.cast_sub hG.1]
    push_cast
    ring
  rwa [he] at h

end Martin
