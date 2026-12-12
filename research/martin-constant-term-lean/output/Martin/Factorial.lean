import Martin.Separation
import Mathlib.Data.Nat.ModEq

/-!
# Separating factorial exponents

Test the relation at r + p(qm) for m positive. An extra factorial then
kills a term modulo p. The terms without a factorial give a relation
in the digit m, whose signatures are the q-spaced sequences. Separate
those signatures, remove the entire lowest layer and cancel one factorial.
This avoids comparing powers of p in the polynomial weights.
-/

noncomputable section
open Filter
open scoped Classical

namespace Martin

/-- The subsequence at multiples of q, including index zero. -/
def sample (q : ℕ) (c : ℕ → ℚ) (m : ℕ) : ℚ := c (q * m)

namespace SplitsFrom

variable {ι : Type*} {N : ℕ}

theorem sample_split {c : ℕ → ℚ} (h : SplitsFrom 0 c c) (q : ℕ) :
    SplitsFrom 1 (sample q c) (sample q c) := by
  intro r _ m
  simp only [sample, Nat.mul_add, Nat.mul_left_comm q _ m]
  exact h (q * r) (Nat.zero_le _) (q * m)

private theorem first_digit (s : Finset ι) (F C : ι → ℕ → ℚ) (d : ι → ℕ)
    {q a : ℕ} (hq : 0 < q)
    (hs : ∀ i ∈ s, SplitsFrom N (F i) (C i))
    (h : ∀ᶠ n : ℕ in atTop, n ≡ a [MOD q] →
      ∑ i ∈ s, (n.factorial : ℚ) ^ d i * F i n = 0)
    (r : ℕ) (hr : N ≤ r) (hra : r ≡ a [MOD q]) (m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ s with d i = 0, F i r * sample q (C i) m = 0 := by
  obtain ⟨L, hL⟩ := eventually_atTop.mp h
  rw [Finset.sum_filter]
  apply eq_zero_of_agree
  have he := (eventually_all_finset s).mpr (fun i hi => hs i hi r hr (q * m))
  filter_upwards [he, eventually_prime_gt L] with p hp hL'
  let n := r + p.val * (q * m)
  have hpn : p.val ≤ n :=
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos hq hm)).trans (Nat.le_add_left ..)
  have hn : n ≡ a [MOD q] := by
    rw [show n = r + q * (p.val * m) by rw [Nat.mul_left_comm q],
      Nat.add_modulus_mul_modEq_iff]
    exact hra
  nth_rw 1 [← hL n (hL'.le.trans hpn) hn]
  refine Agree.sum fun i hi => ?_
  have hd := ((Agree.factorial_zero hpn).pow (d i)).mul (hp i hi)
  by_cases hdi : d i = 0
  · simpa only [hdi, pow_zero, one_mul, ite_true, sample, n] using hd
  · simpa only [hdi, zero_pow hdi, zero_mul, ite_false, sample, n] using hd

private theorem first_group (s : Finset ι) (F C : ι → ℕ → ℚ) (d : ι → ℕ)
    {q a : ℕ} (hq : 0 < q)
    (hs : ∀ i ∈ s, SplitsFrom N (F i) (C i))
    (hc : ∀ i ∈ s, SplitsFrom 0 (C i) (C i))
    (hv : ∀ i ∈ s, ∀ r, N ≤ r → r ≡ a [MOD q] → F i r ≠ 0 →
      ∃ m, 1 ≤ m ∧ sample q (C i) m ≠ 0)
    (h : ∀ᶠ n : ℕ in atTop, n ≡ a [MOD q] →
      ∑ i ∈ s, (n.factorial : ℚ) ^ d i * F i n = 0)
    (z : ℕ → ℚ) (r : ℕ) (hr : N ≤ r) (hra : r ≡ a [MOD q]) :
    ∑ i ∈ s with d i = 0 ∧ sample q (C i) = z, F i r = 0 := by
  by_cases hz : ∃ m, 1 ≤ m ∧ z m ≠ 0
  · obtain ⟨m, hm, hzm⟩ := hz
    have hf (i : ι) (hi : i ∈ s.filter (fun j => d j = 0)) :
        SplitsFrom 1 (fun j => F i r * sample q (C i) j) (sample q (C i)) := by
      simp only [mul_comm (F i r)]
      exact ((hc i (Finset.mem_filter.mp hi).1).sample_split q).mul_const _
    have ht := group _ (fun i j => F i r * sample q (C i) j) (fun i => sample q (C i))
      hf (first_digit s F C d hq hs h r hr hra) z m hm
    rw [Finset.filter_filter] at ht
    apply (mul_eq_zero_iff_right hzm).mp
    rw [Finset.sum_mul]
    exact (Finset.sum_congr rfl fun i hi => by
      rw [(Finset.mem_filter.mp hi).2.2]).trans ht
  · refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨hi, _, he⟩ := Finset.mem_filter.mp hi
    exact Classical.byContradiction fun hn => hz (he ▸ hv i hi r hr hra hn)

/-- A relation on a tail of an arithmetic progression splits into independent
relations by factorial exponent and sampled whole sequence. It already splits
at every index where the digit rules apply. The visibility condition excludes
a nonzero summand whose sampled signature is supported only at zero. -/
theorem factorial_group (s : Finset ι) (F C : ι → ℕ → ℚ) (d : ι → ℕ)
    {q a : ℕ} (hq : 0 < q)
    (hs : ∀ i ∈ s, SplitsFrom N (F i) (C i))
    (hc : ∀ i ∈ s, SplitsFrom 0 (C i) (C i))
    (hv : ∀ i ∈ s, ∀ r, N ≤ r → r ≡ a [MOD q] → F i r ≠ 0 →
      ∃ m, 1 ≤ m ∧ sample q (C i) m ≠ 0)
    (h : ∀ᶠ n : ℕ in atTop, n ≡ a [MOD q] →
      ∑ i ∈ s, (n.factorial : ℚ) ^ d i * F i n = 0)
    (e : ℕ) (z : ℕ → ℚ) (r : ℕ) (hr : N ≤ r) (hra : r ≡ a [MOD q]) :
    ∑ i ∈ s with d i = e ∧ sample q (C i) = z, F i r = 0 := by
  induction e generalizing s d with
  | zero => exact first_group s F C d hq hs hc hv h z r hr hra
  | succ e ih =>
    let u := s.filter fun i => d i = 0
    let t := s.filter fun i => ¬ d i = 0
    let D (i : ι) := d i - 1
    have sub : t ⊆ s := Finset.filter_subset _ _
    have h' : ∀ᶠ n : ℕ in atTop, n ≡ a [MOD q] →
        ∑ i ∈ t, (n.factorial : ℚ) ^ D i * F i n = 0 := by
      filter_upwards [h, eventually_ge_atTop N] with n hn hN hnq
      let g i := sample q (C i)
      have hu : ∑ i ∈ u, F i n = 0 := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := u) (t := u.image g) (g := g)
          (fun i hi => Finset.mem_image_of_mem g hi)]
        refine Finset.sum_eq_zero fun w _ => ?_
        dsimp only [u]
        rw [Finset.filter_filter]
        exact first_group s F C d hq hs hc hv h w n hN hnq
      have split := Finset.sum_filter_add_sum_filter_not s (fun i => d i = 0)
        (fun i => (n.factorial : ℚ) ^ d i * F i n)
      have hu' : ∑ i ∈ u, (n.factorial : ℚ) ^ d i * F i n = 0 :=
        (Finset.sum_congr rfl (fun i hi => by
          rw [(Finset.mem_filter.mp hi).2, pow_zero, one_mul])).trans hu
      rw [hu', zero_add, hn hnq] at split
      apply (mul_eq_zero_iff_left (Nat.cast_ne_zero (R := ℚ) |>.mpr (Nat.factorial_ne_zero n))).mp
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun i hi => ?_).trans split
      have hnz := (Finset.mem_filter.mp hi).2
      rw [← mul_assoc, ← pow_succ', show D i + 1 = d i from Nat.sub_add_cancel
        (Nat.pos_of_ne_zero hnz)]
    have hi := ih t D (fun i h => hs i (sub h)) (fun i h => hc i (sub h))
      (fun i h => hv i (sub h)) h'
    have heq : t.filter (fun i => D i = e ∧ sample q (C i) = z) =
        s.filter (fun i => d i = e.succ ∧ sample q (C i) = z) := by
      ext i
      simp only [t, D, Finset.mem_filter]
      grind
    rwa [heq] at hi

end SplitsFrom
end Martin
