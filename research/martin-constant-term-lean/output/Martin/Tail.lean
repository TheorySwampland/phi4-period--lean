import Martin.Grouping
import Martin.Count

/-!
# Removing an initial gap from a Martin relation

At index p m the constant-term digit at zero is one. Hence a tail
determines every positive moment directly, even when some vanish.
If factorial exponents differ, the smaller side has no positive
moments at all. This gives a tail theorem for all finite multigraphs
with at least two vertices, including those without a tree packing.
-/

noncomputable section

open Filter ResearchAtlas.Atlas0025MartinSequenceCompleteness

namespace Martin

theorem Agree.sub {p : PrimeIndex} {a b c d : ℚ}
    (h : Agree p a b) (k : Agree p c d) : Agree p (a - c) (b - d) := by
  obtain ⟨x, y, rfl, rfl, e⟩ := h
  obtain ⟨u, v, rfl, rfl, f⟩ := k
  exact ⟨x - u, y - v, rfl, rfl, by rw [map_sub, map_sub, e, f]⟩

theorem eventually_prime_mul {m : ℕ} (hm : 0 < m) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∀ᶠ p : PrimeIndex in atTop, P (p.val * m) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_prime_gt N] with p hp
  exact hN _ (hp.le.trans (Nat.le_mul_of_pos_right _ hm))

variable {σ τ : Type*}

theorem moments_prime_mul (f : Laurent σ) (m : ℕ) :
    ∀ᶠ p : PrimeIndex in atTop, Agree p (moments f (p.val * m)) (moments f m) := by
  simpa only [Nat.zero_add, moments_zero, one_mul] using moments_lucas f 0 m

/-- The exceptional pure sequence is supported at zero. -/
theorem moments_zero_of_eventually_zero (f : Laurent σ)
    (h : ∀ᶠ n in atTop, moments f n = 0) (m : ℕ) (hm : 0 < m) :
    moments f m = 0 := by
  apply eq_zero_of_agree
  filter_upwards [eventually_prime_mul hm h, moments_prime_mul f m] with p hp hx
  rwa [hp] at hx

/-- No positivity or common lattice is needed for equality of pure sequences. -/
theorem moments_eq_of_eventually_eq (f : Laurent σ) (g : Laurent τ)
    (h : ∀ᶠ n in atTop, moments f n = moments g n) : moments f = moments g := by
  funext m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  apply sub_eq_zero.mp
  apply eq_zero_of_agree
  filter_upwards [eventually_prime_mul hm h, moments_prime_mul f m, moments_prime_mul g m]
    with p hp hf hg
  simpa only [hp, sub_self] using hf.sub hg

private theorem zero_of_extra_factorial (f : Laurent σ) (g : Laurent τ)
    {d e : ℕ} (hd : d < e)
    (h : ∀ᶠ n : ℕ in atTop,
      (n.factorial : ℚ) ^ d * moments f n = (n.factorial : ℚ) ^ e * moments g n) :
    ∀ m, 0 < m → moments f m = 0 := by
  intro m hm
  apply eq_zero_of_agree
  filter_upwards [eventually_prime_mul hm h, moments_prime_mul f m, moments_prime_mul g m]
    with p hp hf hg
  let n := p.val * m
  have he : e = d + (e - d) := (Nat.add_sub_of_le hd.le).symm
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [he, pow_add, mul_assoc, mul_right_inj' (pow_ne_zero d hn)] at hp
  have hfac := (Agree.factorial_zero (p := p) (Nat.le_mul_of_pos_right p.val hm)).pow (e - d)
  have heq := hf.sub (hfac.mul hg)
  simpa only [hp, sub_self, zero_pow (Nat.sub_pos_of_lt hd).ne', zero_mul, sub_zero] using heq

/-- Factorial powers times pure Laurent moments are rigid on positive tails,
including the case of identically zero positive moments. -/
theorem factorial_moments_rigidity (f : Laurent σ) (g : Laurent τ) (d e : ℕ)
    (h : ∀ᶠ n : ℕ in atTop,
      (n.factorial : ℚ) ^ d * moments f n = (n.factorial : ℚ) ^ e * moments g n) :
    moments f = moments g ∧ (d = e ∨ ∀ m, 0 < m → moments f m = 0) := by
  have cancel (n : ℕ) (k : ℕ) : (n.factorial : ℚ) ^ k ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rcases lt_trichotomy d e with hlt | rfl | hgt
  · have hz := zero_of_extra_factorial f g hlt h
    refine ⟨moments_eq_of_eventually_eq f g ?_, .inr hz⟩
    filter_upwards [h, eventually_gt_atTop 0] with n hn hpos
    rw [hz n hpos, mul_zero, eq_comm, mul_eq_zero_iff_left (cancel n e)] at hn
    exact (hz n hpos).trans hn.symm
  · refine ⟨moments_eq_of_eventually_eq f g ?_, .inl rfl⟩
    exact h.mono fun n hn => mul_left_cancel₀ (cancel n _) hn
  · have hz := zero_of_extra_factorial g f hgt (h.mono fun _ hn => hn.symm)
    have heq : moments f = moments g := by
      apply moments_eq_of_eventually_eq
      filter_upwards [h, eventually_gt_atTop 0] with n hn hpos
      rw [hz n hpos, mul_zero, mul_eq_zero_iff_left (cancel n d)] at hn
      exact hn.trans (hz n hpos).symm
    exact ⟨heq, .inr (heq.symm ▸ hz)⟩

/-- Tail recovery for the actual unordered Martin counts. There is no
primitivity, connectedness or equality-of-sizes hypothesis here. -/
theorem martin_tail {V E W D : Type*} [Finite V] [Finite E] [Finite W] [Finite D]
    (H : Graph V E) (K : Graph W D) (hH : 2 ≤ H.vertexSet.ncard) (hK : 2 ≤ K.vertexSet.ncard)
    (h : ∀ᶠ r : ℕ in atTop, martinTerm H r = martinTerm K r) :
    ∀ r : ℕ, martinTerm H r = martinTerm K r := by
  obtain ⟨hm, hd⟩ := factorial_moments_rigidity (phi H) (phi K) H.edgeSet.ncard K.edgeSet.ncard
    (h.mono fun r hr => (martinTerm_eq_iff_weighted_moments_eq H K hH hK r).mp hr)
  intro r
  rw [martinTerm_eq_iff_weighted_moments_eq H K hH hK, ← hm]
  rcases hd with he | hz
  · rw [he]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  rw [hz r hr, mul_zero, mul_zero]

end Martin
