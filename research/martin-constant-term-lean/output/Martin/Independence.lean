import Martin.Pure
import Martin.Arithmetic

/-!
# Relations on arithmetic progressions for positive moment sequences

The intermediate signature sampled at multiples of q determines the full
signature, by arithmetic-progression recovery. Polynomial relations on any
one tail of a residue class therefore already imply identities of coefficients.
-/

open Filter
open scoped Classical

namespace Martin

variable {ι : Type*} {D : ι → Type*}

theorem sample_moments_inj {σ τ : Type*} {f : Laurent σ} {g : Laurent τ}
    (hf : ∀ n, 0 < moments f n) (hg : ∀ n, 0 < moments g n) {q : ℕ} (hq : 0 < q)
    (h : sample q (moments f) = sample q (moments g)) : moments f = moments g := by
  apply moments_eq_of_progression f g hf hg q 0 hq
  refine Eventually.of_forall fun n hn => ?_
  obtain ⟨m, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hn
  exact congrFun h m

/-- For positive moment signatures one can use the original (unsampled)
signature in every factorial layer. The conclusion includes every index in
the given residue class after the shifts, even before the supplied tail. -/
theorem factorial_grouping_progression (s : Finset ι)
    (Φ b : (i : ι) → Laurent (D i)) (k d : ι → ℕ) (P : ι → Polynomial ℚ)
    (hp : ∀ i ∈ s, ∀ n, 0 < moments (Φ i) n) (q a : ℕ) (hq : 0 < q)
    (h : ∀ᶠ n : ℕ in atTop, n ≡ a [MOD q] →
      ∑ i ∈ s, (n.factorial : ℚ) ^ d i * term (Φ i) (b i) (k i) (P i) n = 0)
    (e : ℕ) (z : ℕ → ℚ) (r : ℕ) (hr : ∀ i ∈ s, k i ≤ r) (hra : r ≡ a [MOD q]) :
    ∑ i ∈ s with d i = e ∧ moments (Φ i) = z, term (Φ i) (b i) (k i) (P i) r = 0 := by
  by_cases hex : ∃ j ∈ s, moments (Φ j) = z
  · obtain ⟨j, hj, rfl⟩ := hex
    have heq : s.filter (fun i => d i = e ∧ moments (Φ i) = moments (Φ j)) =
        s.filter (fun i => d i = e ∧ sample q (moments (Φ i)) = sample q (moments (Φ j))) :=
      Finset.filter_congr fun i hi => and_congr Iff.rfl
        ⟨congrArg (sample q), sample_moments_inj (hp i hi) (hp j hj) hq⟩
    rw [heq]
    exact SplitsFrom.factorial_group s (fun i => term (Φ i) (b i) (k i) (P i))
      (fun i => moments (Φ i)) d hq (fun i hi => term_split _ _ _ _ (hr i hi))
      (fun i _ => moments_split (Φ i) 0)
      (fun i hi _ _ _ _ => ⟨1, le_rfl, (hp i hi _).ne'⟩) h e _ r le_rfl hra
  · push Not at hex
    rw [Finset.filter_false_of_mem (fun i hi h => hex i hi h.2), Finset.sum_empty]

/-- Polynomial coefficient cancellation on every joint fibre of the
factorial exponent and the pure moment sequence. -/
theorem positive_moment_cancellation (s : Finset ι) (Φ : (i : ι) → Laurent (D i))
    (d : ι → ℕ) (P : ι → Polynomial ℚ)
    (hp : ∀ i ∈ s, ∀ n, 0 < moments (Φ i) n) (q a : ℕ) (hq : 0 < q)
    (h : ∀ᶠ n : ℕ in atTop, n ≡ a [MOD q] →
      ∑ i ∈ s, (n.factorial : ℚ) ^ d i * ((P i).eval ↑n * moments (Φ i) n) = 0)
    (e : ℕ) (z : ℕ → ℚ) :
    ∑ i ∈ s with d i = e ∧ moments (Φ i) = z, P i = 0 := by
  let t := s.filter fun i => d i = e ∧ moments (Φ i) = z
  by_contra hne
  obtain ⟨i, hi⟩ := Finset.nonempty_of_ne_empty (s := t) (fun ht =>
    hne (show ∑ j ∈ t, P j = 0 by rw [ht, Finset.sum_empty]))
  have hz : ∀ j ∈ t, moments (Φ j) = z := fun _ hj => (Finset.mem_filter.mp hj).2.2
  obtain ⟨n, ha, hn⟩ := ((Nat.frequently_modEq hq.ne' a).and_eventually
    (eventually_eval_ne_zero hne)).exists
  have hzn : 0 < z n := hz i hi ▸ hp i (Finset.mem_filter.mp hi).1 n
  apply mul_ne_zero hn hzn.ne'
  rw [← eval_sum_moments (s := t) (C := fun j => moments (Φ j)) hz P n]
  have h' := factorial_grouping_progression s Φ (fun _ => 1) (fun _ => 0) d P hp q a hq
    (by simpa only [term, one_mul, Nat.sub_zero, moments]) e z n (fun _ _ => Nat.zero_le _) ha
  simpa only [term, one_mul, Nat.sub_zero, moments, t] using h'

/-- From coefficient cancellation within whole-sequence fibres back to the
original polynomial relation, identically on all indices. -/
theorem sequence_cancel {α : Type*} (s : Finset ι) (A : ι → ℕ → α) (v : α → ℚ)
    (P : ι → Polynomial ℚ) (h : ∀ z, ∑ i ∈ s with A i = z, P i = 0) (n : ℕ) :
    ∑ i ∈ s, (P i).eval ↑n * v (A i n) = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := s.image A) (g := A)
    (fun i hi => Finset.mem_image_of_mem A hi)]
  refine Finset.sum_eq_zero fun z _ => ?_
  have heq := eval_sum_moments (s := s.filter fun i => A i = z)
    (C := fun i r => v (A i r)) (z := fun r => v (z r))
    (fun i hi => by rw [(Finset.mem_filter.mp hi).2]) P n
  exact heq.trans (by rw [h z, Polynomial.eval_zero, zero_mul])

end Martin
