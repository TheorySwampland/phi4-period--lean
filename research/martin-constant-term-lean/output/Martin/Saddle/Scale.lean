import Martin.Saddle.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Comparing saddle bounds on square indices

The exponential base orders the square subsequences. At equal bases the
smaller dimension wins, since even one extra factor of t is unbounded.
-/

open Filter

namespace Martin.Saddle

variable {a b : ℕ → ℚ} {c e : ℝ} {d f : ℕ}

/-- A strict comparison of scales eventually separates the square subsequences. -/
theorem Scale.eventually_lt (h : Scale a c d) (k : Scale b e f)
    (hlt : c < e ∨ c = e ∧ f < d) :
    ∀ᶠ t : ℕ in atTop, a (t ^ 2) < b (t ^ 2) := by
  obtain ⟨hc, _, B, _, hB, ha⟩ := h
  obtain ⟨he, L, _, hL, _, hb⟩ := k
  have hcmp : ∀ᶠ t : ℕ in atTop,
      (t : ℝ) ^ f * (B * c ^ (t ^ 2)) < (t : ℝ) ^ d * (L * e ^ (t ^ 2)) := by
    rcases hlt with hce | ⟨rfl, hfd⟩
    · have hr := div_nonneg hc.le he.le
      have hr' := (div_lt_one he).2 hce
      have hlim := tendsto_pow_const_mul_const_pow_of_lt_one f hr hr'
      filter_upwards [hlim.eventually (gt_mem_nhds (div_pos hL hB)), eventually_ge_atTop 1]
        with t ht ht1
      have hsq : t ≤ t ^ 2 := le_self_pow₀ ht1 (by decide)
      have hsmall := (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr'.le hsq)
        (pow_nonneg (Nat.cast_nonneg t) f)).trans_lt ht
      rw [div_pow, ← mul_div_assoc, div_lt_div_iff₀ (pow_pos he _) hB] at hsmall
      rw [mul_comm B, ← mul_assoc]
      exact hsmall.trans_le (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by exact_mod_cast ht1)))
    · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (B / L)),
        eventually_ge_atTop 1] with t ht ht1
      have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht1
      calc
        (t : ℝ) ^ f * (B * c ^ (t ^ 2))
            < (t : ℝ) ^ f * ((t * L) * c ^ (t ^ 2)) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
                ((div_lt_iff₀ hL).mp ht) (pow_pos hc _)) (pow_pos (zero_lt_one.trans_le ht') _)
        _ = (t : ℝ) ^ (f + 1) * (L * c ^ (t ^ 2)) := by simp only [pow_succ, mul_assoc]
        _ ≤ (t : ℝ) ^ d * (L * c ^ (t ^ 2)) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht' hfd) (by positivity)
  filter_upwards [ha, hb, hcmp] with t hta htb ht
  have hlt := (mul_le_mul_of_nonneg_left hta.2 (pow_nonneg (Nat.cast_nonneg t) f)).trans_lt
    (ht.trans_le (mul_le_mul_of_nonneg_left htb.1 (pow_nonneg (Nat.cast_nonneg t) d)))
  rw [mul_left_comm] at hlt
  exact_mod_cast lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left hlt (by positivity)) (by positivity)

/-- Agreement on any unbounded set of square indices determines both parameters. -/
theorem Scale.eq_of_frequently_eq (h : Scale a c d) (k : Scale b e f)
    (heq : ∃ᶠ t : ℕ in atTop, a (t ^ 2) = b (t ^ 2)) : c = e ∧ d = f := by
  have h₁ : ¬ (c < e ∨ c = e ∧ f < d) :=
    fun hlt => heq ((h.eventually_lt k hlt).mono fun _ ht => ht.ne)
  have h₂ : ¬ (e < c ∨ e = c ∧ d < f) :=
    fun hlt => heq ((k.eventually_lt h hlt).mono fun _ ht => ht.ne')
  have hce := le_antisymm (le_of_not_gt fun hec => h₂ (.inl hec))
    (le_of_not_gt fun hce => h₁ (.inl hce))
  exact ⟨hce, le_antisymm (le_of_not_gt fun hfd => h₁ (.inr ⟨hce, hfd⟩))
    (le_of_not_gt fun hdf => h₂ (.inr ⟨hce.symm, hdf⟩))⟩

/-- A single sequence admits at most one exponential base and dimension. -/
theorem Scale.unique (h : Scale a c d) (k : Scale a e f) : c = e ∧ d = f :=
  h.eq_of_frequently_eq k (.of_forall fun _ => rfl)

end Martin.Saddle
