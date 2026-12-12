import Martin.Tail
import Martin.Factorial
import Martin.Rational

/-!
# Pure moments with factorial powers

An eventual polynomial relation on pure moments vanishes coefficientwise
after grouping by factorial exponent and by the entire moment sequence.
The only exception on positive indices is the sequence supported at zero.
-/

open Filter
open scoped Classical

namespace Martin

variable {ι : Type*} {D : ι → Type*}

theorem sample_one (c : ℕ → ℚ) : sample 1 c = c := by
  funext m
  simp [sample]

/-- A nonzero polynomial has only finitely many natural-number roots. -/
theorem eventually_eval_ne_zero {P : Polynomial ℚ} (hp : P ≠ 0) :
    ∀ᶠ n : ℕ in atTop, P.eval ↑n ≠ 0 := by
  rw [← Nat.cofinite_eq_atTop]
  exact (Nat.cast_injective (R := ℚ)).tendsto_cofinite.eventually
    (Polynomial.eventually_eval_ne_zero_cofinite hp)

/-- Recognition of polynomial identities within a fibre. -/
theorem eval_sum_moments {s : Finset ι} {C : ι → ℕ → ℚ} {z : ℕ → ℚ}
    (hc : ∀ i ∈ s, C i = z) (P : ι → Polynomial ℚ) (n : ℕ) :
    (∑ i ∈ s, (P i).eval ↑n * C i n) = (∑ i ∈ s, P i).eval ↑n * z n := by
  rw [Polynomial.eval_finsetSum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => by rw [hc i hi]

/-- The pure-moment version has no visibility hypothesis: a signature that
vanishes on every positive index makes the original summand zero there. -/
theorem factorial_moment_cancellation (s : Finset ι) (Φ : (i : ι) → Laurent (D i))
    (d : ι → ℕ) (P : ι → Polynomial ℚ)
    (h : ∀ᶠ n : ℕ in atTop,
      ∑ i ∈ s, (n.factorial : ℚ) ^ d i * ((P i).eval ↑n * moments (Φ i) n) = 0)
    (e : ℕ) (z : ℕ → ℚ) (hz : ∃ m, 0 < m ∧ z m ≠ 0) :
    ∑ i ∈ s with d i = e ∧ moments (Φ i) = z, P i = 0 := by
  let C (i : ι) := moments (Φ i)
  let F (i : ι) (n : ℕ) := (P i).eval ↑n * C i n
  have hs (i : ι) (_ : i ∈ s) : SplitsFrom 1 (F i) (C i) :=
    (moments_split (Φ i) 1).mul_eval (P i)
  have hv (i : ι) (_ : i ∈ s) (n : ℕ) (hn : 1 ≤ n) (_ : n ≡ 0 [MOD 1])
      (hf : F i n ≠ 0) : ∃ m, 1 ≤ m ∧ sample 1 (C i) m ≠ 0 :=
    ⟨n, hn, by simpa only [sample, one_mul] using (mul_ne_zero_iff.mp hf).2⟩
  let t := s.filter fun i => d i = e ∧ moments (Φ i) = z
  have ht (i) (hi : i ∈ t) : C i = z := (Finset.mem_filter.mp hi).2.2
  have he (n : ℕ) (hn : 1 ≤ n) : (∑ i ∈ t, P i).eval ↑n * z n = 0 := by
    rw [← eval_sum_moments ht P]
    have h' := SplitsFrom.factorial_group s F C d (q := 1) (a := 0) Nat.one_pos hs
      (fun i _ => moments_split (Φ i) 0) hv (h.mono fun n hu _ => hu) e z n hn Nat.modEq_one
    simpa only [sample_one, t, F, C] using h'
  by_contra hne
  obtain ⟨i, hi⟩ := Finset.nonempty_of_ne_empty (s := t) (fun hempty =>
    hne (show ∑ j ∈ t, P j = 0 by rw [hempty, Finset.sum_empty]))
  have ht' : ∀ᶠ n : ℕ in atTop, z n = 0 := by
    filter_upwards [eventually_eval_ne_zero hne, eventually_ge_atTop 1] with n hN hn
    exact (mul_eq_zero_iff_left hN).mp (he n hn)
  obtain ⟨m, hm, hzm⟩ := hz
  rw [← ht i hi] at ht' hzm
  exact hzm (moments_zero_of_eventually_zero (Φ i) ht' m hm)

/-- Distinct pairs of factorial exponent and nonexceptional sequence are
independent over the field of rational functions on a tail. -/
theorem factorial_moment_independence (s : Finset ι) (Φ : (i : ι) → Laurent (D i))
    (d : ι → ℕ) (P : ι → RatFunc ℚ)
    (hd : Set.InjOn (fun i => (d i, moments (Φ i))) (s : Set ι))
    (hnz : ∀ i ∈ s, ∃ m, 0 < m ∧ moments (Φ i) m ≠ 0)
    (h : ∀ᶠ n : ℕ in atTop, ∑ i ∈ s, RatFunc.eval (RingHom.id ℚ) ↑n (P i) *
      ((n.factorial : ℚ) ^ d i * moments (Φ i) n) = 0) :
    ∀ i ∈ s, P i = 0 := by
  obtain ⟨Q, heval, hsum⟩ := clear_ratFunc_relation s P
    (fun i n => (n.factorial : ℚ) ^ d i * moments (Φ i) n)
  have hQ : ∀ᶠ n : ℕ in atTop,
      ∑ i ∈ s, (n.factorial : ℚ) ^ d i * ((Q i).eval ↑n * moments (Φ i) n) = 0 := by
    filter_upwards [h, heval] with n hn he
    refine Eq.trans (Finset.sum_congr rfl ?_) ((he s (Finset.Subset.refl _)).mpr hn)
    exact fun i _ => mul_left_comm ..
  intro i hi
  have eq : s.filter (fun j => d j = d i ∧ moments (Φ j) = moments (Φ i)) = {i} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun x => hd x.1 hi (Prod.ext x.2.1 x.2.2), by rintro rfl; exact ⟨hi, rfl, rfl⟩⟩
  have hz := factorial_moment_cancellation s Φ d Q hQ (d i) _ (hnz i hi)
  rw [eq] at hz
  simpa using (hsum {i} (Finset.singleton_subset_iff.mpr hi)).mp hz

end Martin
