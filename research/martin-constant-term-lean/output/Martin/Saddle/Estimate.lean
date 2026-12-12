import Martin.Saddle.Minimum
import Martin.Saddle.Extraction
import Martin.Saddle.Window
import Martin.Saddle.Scale

/-!
# Exponential base and dimension from a moment sequence

Square indices already suffice for two-sided bounds, and for comparing
different alphabets or different coordinate sets. We need neither the
leading Gaussian constant nor a complete asymptotic expansion.
-/

open Filter

namespace Martin.Saddle

private theorem normalize {t c s m L B : ℝ} {d : ℕ}
    (ht : 1 ≤ t) (hc : 0 < c) (hL : 0 < L)
    (hs : L * t ^ d ≤ s ∧ s ≤ B * t ^ d)
    (he : c * s = (2 * t ^ 2 + 1) ^ d * m) :
    L / 3 ^ d * c ≤ t ^ d * m ∧ t ^ d * m ≤ B * c := by
  have htp := zero_lt_one.trans_le ht
  have ht' := pow_pos htp d
  have h3 : 0 < (3 : ℝ) ^ d := by positivity
  have hm : 0 < m :=
    pos_of_mul_pos_right (he ▸ mul_pos hc ((mul_pos hL ht').trans_le hs.1)) (by positivity)
  have hlo : t ^ d * t ^ d ≤ (2 * t ^ 2 + 1) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) d
  have hhi : (2 * t ^ 2 + 1) ^ d ≤ 3 ^ d * (t ^ d * t ^ d) := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) d
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ h3]
    apply le_of_mul_le_mul_right _ ht'
    calc
      L * c * t ^ d = c * (L * t ^ d) := by ring
      _ ≤ c * s := mul_le_mul_of_nonneg_left hs.1 hc.le
      _ = _ := he
      _ ≤ (3 ^ d * (t ^ d * t ^ d)) * m := mul_le_mul_of_nonneg_right hhi hm.le
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ ht'
    calc
      t ^ d * (t ^ d * m) = (t ^ d * t ^ d) * m := (mul_assoc ..).symm
      _ ≤ (2 * t ^ 2 + 1) ^ d * m := mul_le_mul_of_nonneg_right hlo hm.le
      _ = c * s := he.symm
      _ ≤ c * (B * t ^ d) := mul_le_mul_of_nonneg_left hs.2 hc.le
      _ = _ := by ring

/-- Two-sided bounds on the central coefficient at square indices for an
arbitrary finite alphabet of cube steps containing zero and all signed axes. -/
theorem scale_at_minimum {A D : Type*} [Fintype A] [Fintype D]
    (v : A → D → ℤ) (hs : Small v) (hv : Rich v) (x : D → ℝ)
    (hx : ∀ y, value v x ≤ value v y) :
    Scale (moments (poly v)) (value v x) (Fintype.card D) := by
  have hp := value_pos v hv x
  obtain ⟨L, B, hL, hB, hb⟩ :=
    sum_bounds v (weight v x) hs hv (centered_of_minimum v hv x hx)
  refine ⟨hp, L / 3 ^ Fintype.card D, B, by positivity, hB, ?_⟩
  filter_upwards [hb, eventually_ge_atTop 1] with t ht h1
  have he := fourier_extraction v hs x hp (t ^ 2)
  rw [Nat.cast_pow] at he
  exact normalize (by exact_mod_cast h1) (pow_pos hp _) hL ht he

/-- Infinite square-index coincidences force both parameters to agree. -/
theorem identify {A D B E : Type*} [Fintype A] [Fintype D] [Fintype B] [Fintype E]
    (u : A → D → ℤ) (v : B → E → ℤ) (hu : Small u) (hv : Small v)
    (hu' : Rich u) (hv' : Rich v) (x : D → ℝ) (y : E → ℝ)
    (hx : ∀ t, value u x ≤ value u t) (hy : ∀ t, value v y ≤ value v t)
    (h : ∃ᶠ n : ℕ in atTop, moments (poly u) (n ^ 2) = moments (poly v) (n ^ 2)) :
    value u x = value v y ∧ Fintype.card D = Fintype.card E :=
  (scale_at_minimum u hu hu' x hx).eq_of_frequently_eq (scale_at_minimum v hv hv' y hy) h

end Martin.Saddle
