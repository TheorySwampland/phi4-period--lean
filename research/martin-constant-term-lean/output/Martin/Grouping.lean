import Martin.Lucas
import Martin.Separation

/-!
# Grouping rational Laurent moments with polynomial weights

The algebraic grouping step of sequence.md, lines 24–32. The signatures
are functions on all natural numbers. The indices of the original relation
are only required on a tail. No positivity, common dimension, convergence,
or motivic realization is assumed.
-/

noncomputable section

open Filter
open scoped Classical

namespace Martin

variable {σ : Type*}

theorem moments_split (f : Laurent σ) (N : ℕ) :
    SplitsFrom N (moments f) (moments f) :=
  fun r _ m => moments_lucas f r m

/-- Indices below the shift play no role. Natural subtraction is used to
make the expression a total function on the natural numbers. -/
def term (f b : Laurent σ) (k : ℕ) (P : Polynomial ℚ) (n : ℕ) : ℚ :=
  P.eval ↑n * ct (b * f ^ (n - k))

theorem term_split (f b : Laurent σ) (k : ℕ) (P : Polynomial ℚ) {N : ℕ} (hk : k ≤ N) :
    SplitsFrom N (term f b k P) (moments f) :=
  SplitsFrom.mul_eval (f := fun n => ct (b * f ^ (n - k)))
    (fun r hr m => shifted_lucas f b k r m (hk.trans hr)) P

variable {ι : Type*} {D : ι → Type*}

/-- No increase in the onset of vanishing is necessary once all the
shifts have been reached. The conclusion is simultaneous in the fibre. -/
theorem grouping_from (s : Finset ι) (Φ b : (i : ι) → Laurent (D i))
    (k : ι → ℕ) (P : ι → Polynomial ℚ) (N : ℕ) (hk : ∀ i ∈ s, k i ≤ N)
    (h : ∀ n, N ≤ n → ∑ i ∈ s, term (Φ i) (b i) (k i) (P i) n = 0) :
    ∀ n, N ≤ n → ∀ z : ℕ → ℚ,
      ∑ i ∈ s with moments (Φ i) = z, term (Φ i) (b i) (k i) (P i) n = 0 := by
  intro n hn z
  exact SplitsFrom.group s (fun i => term (Φ i) (b i) (k i) (P i))
    (fun i => moments (Φ i)) (fun i hi => term_split _ _ _ _ (hk i hi)) h z n hn

/-- **Constant-term grouping.** Arbitrary finite families, coordinate types,
rational Laurent numerators, natural shifts, and rational polynomial weights.
The equality in the filter is extensional equality of the *whole* sequence. -/
theorem constant_term_grouping (s : Finset ι) (Φ b : (i : ι) → Laurent (D i))
    (k : ι → ℕ) (P : ι → Polynomial ℚ)
    (h : ∀ᶠ n : ℕ in atTop,
      ∑ i ∈ s, (P i).eval ↑n * ct (b i * Φ i ^ (n - k i)) = 0) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℕ → ℚ,
      ∑ i ∈ s with moments (Φ i) = z,
        (P i).eval ↑n * ct (b i * Φ i ^ (n - k i)) = 0 := by
  have hs : ∀ᶠ n : ℕ in atTop, ∀ i ∈ s, k i ≤ n :=
    (eventually_all_finset s).mpr fun i _ => eventually_ge_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs.and h)
  exact eventually_atTop.mpr ⟨N, grouping_from s Φ b k P N (hN N le_rfl).1
    (fun n hn => (hN n hn).2)⟩

end Martin
