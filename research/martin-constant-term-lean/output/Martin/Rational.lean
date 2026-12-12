import Martin.Grouping
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Rational function weights

Clear reduced denominators on the whole finite family before evaluating.
A single tail avoids every pole, independently of the fibre under consideration.
The identity in the function field also recovers exact coefficient cancellation.
-/

noncomputable section

open Filter
open scoped Classical

namespace Martin

variable {ι : Type*}

section

variable {K : Type*} [Field K] [CharZero K]

/-- A common polynomial denominator and cleared numerators, with both
pointwise control on a tail and exact cancellation on every subfamily. -/
theorem clear_ratFunc (s : Finset ι) (P : ι → RatFunc K) :
    ∃ (d : Polynomial K) (Q : ι → Polynomial K), d ≠ 0 ∧
      (∀ᶠ n : ℕ in atTop, d.eval ↑n ≠ 0 ∧ ∀ i ∈ s,
        (Q i).eval ↑n = d.eval ↑n * RatFunc.eval (RingHom.id K) ↑n (P i)) ∧
      (∀ t ⊆ s, (∑ i ∈ t, Q i) = 0 ↔ ∑ i ∈ t, P i = 0) := by
  let d := ∏ i ∈ s, (P i).denom
  let q (i : ι) := ∏ j ∈ s.erase i, (P j).denom
  let Q (i : ι) := q i * (P i).num
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (P i).denom_ne_zero
  have hprod (i : ι) (hi : i ∈ s) : q i * (P i).denom = d :=
    Finset.prod_erase_mul s (fun j => (P j).denom) hi
  have hcross (i : ι) (hi : i ∈ s) : Q i * (P i).denom = d * (P i).num := by
    rw [← hprod i hi, mul_right_comm]
  refine ⟨d, Q, hd, ?_, ?_⟩
  · have htail : ∀ᶠ n : ℕ in atTop, d.eval ↑n ≠ 0 := by
      rw [← Nat.cofinite_eq_atTop]
      exact (Nat.cast_injective (R := K)).tendsto_cofinite.eventually
        (Polynomial.eventually_eval_ne_zero_cofinite hd)
    filter_upwards [htail] with n hn
    refine ⟨hn, fun i hi => ?_⟩
    have hden : (P i).denom.eval (n : K) ≠ 0 := by
      intro hz
      apply hn
      rw [← hprod i hi, Polynomial.eval_mul, hz, mul_zero]
    rw [RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id, ← mul_div_assoc,
      eq_div_iff hden, ← Polynomial.eval_mul, ← Polynomial.eval_mul, hcross i hi]
  · intro t ht
    have hmap : algebraMap (Polynomial K) (RatFunc K) (∑ i ∈ t, Q i) =
        algebraMap (Polynomial K) (RatFunc K) d * ∑ i ∈ t, P i := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← RatFunc.num_div_denom (P i), ← mul_div_assoc,
        eq_div_iff (RatFunc.algebraMap_ne_zero (P i).denom_ne_zero),
        ← map_mul, ← map_mul, hcross i (ht hi)]
    rw [← map_eq_zero_iff _ (RatFunc.algebraMap_injective K), hmap,
      mul_eq_zero_iff_left (RatFunc.algebraMap_ne_zero hd)]

/-- Clearing denominators preserves all subfamily relations at once, for
arbitrary sequences valued in the coefficient field, and preserves coefficient identities. -/
theorem clear_ratFunc_relation (s : Finset ι) (P : ι → RatFunc K) (A : ι → ℕ → K) :
    ∃ Q : ι → Polynomial K,
      (∀ᶠ n : ℕ in atTop, ∀ t ⊆ s, (∑ i ∈ t, (Q i).eval ↑n * A i n) = 0 ↔
        ∑ i ∈ t, RatFunc.eval (RingHom.id K) ↑n (P i) * A i n = 0) ∧
      (∀ t ⊆ s, (∑ i ∈ t, Q i) = 0 ↔ ∑ i ∈ t, P i = 0) := by
  obtain ⟨d, Q, _, heval, hsum⟩ := clear_ratFunc s P
  refine ⟨Q, ?_, hsum⟩
  filter_upwards [heval] with n hn t ht
  have h : (∑ i ∈ t, (Q i).eval ↑n * A i n) =
      d.eval ↑n * ∑ i ∈ t, RatFunc.eval (RingHom.id K) ↑n (P i) * A i n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hn.2 i (ht hi), mul_assoc]
  rw [h, mul_eq_zero_iff_left hn.1]

end

/-- The algebraic grouping theorem with unrestricted rational function
weights. Regularity at zero is unnecessary for this tail statement. -/
theorem constant_term_grouping_ratFunc {D : ι → Type*} (s : Finset ι)
    (Φ b : (i : ι) → Laurent (D i)) (k : ι → ℕ) (P : ι → RatFunc ℚ)
    (h : ∀ᶠ n : ℕ in atTop,
      ∑ i ∈ s, RatFunc.eval (RingHom.id ℚ) ↑n (P i) * ct (b i * Φ i ^ (n - k i)) = 0) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℕ → ℚ,
      ∑ i ∈ s with moments (Φ i) = z,
        RatFunc.eval (RingHom.id ℚ) ↑n (P i) * ct (b i * Φ i ^ (n - k i)) = 0 := by
  obtain ⟨Q, hQ, _⟩ := clear_ratFunc_relation s P (fun i n => ct (b i * Φ i ^ (n - k i)))
  have hpoly := constant_term_grouping s Φ b k Q (by
    filter_upwards [h, hQ] with n hn hq
    exact (hq s (Finset.Subset.refl _)).2 hn)
  filter_upwards [hpoly, hQ] with n hn hq z
  exact (hq _ (Finset.filter_subset _ _)).1 (hn z)

end Martin
