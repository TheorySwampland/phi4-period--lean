import Martin.Grouping
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.ModEq

/-!
# Separating signatures along a single arithmetic progression

A finite pigeonhole argument gives some residue class of primes occurring
arbitrarily far out. Each inserted digit translates the index modulo `q`
by a fixed amount. After `q` identical insertions the translation vanishes.
Thus the relation separates the pointwise `q`th powers of the signatures,
and separates the signatures themselves if they are nonnegative or `q` is odd.
-/

open Filter
open scoped Classical

namespace Martin.SplitsFrom

variable {N : ℕ} {ι : Type*}

private theorem eq_zero_of_frequent_agree {x : ℚ}
    (h : ∃ᶠ p : PrimeIndex in atTop, Agree p 0 x) : x = 0 := by
  by_contra hx
  obtain ⟨p, hp, hi⟩ := (h.and_eventually (eventually_regular x⁻¹)).exists
  have h01 : Agree p 0 1 := by simpa [hx] using hp.mul (Agree.refl hi)
  obtain ⟨u, v, hu, hv, he⟩ := h01
  rw [show u = 0 from Subtype.ext hu, show v = 1 from Subtype.ext hv,
    map_zero, map_one] at he
  exact zero_ne_one he

private theorem recurring_prime_class (q : ℕ) (hq : 0 < q) :
    ∃ b : ℕ, ∃ᶠ p : PrimeIndex in atTop, p.val ≡ b [MOD q] := by
  let : Nonempty PrimeIndex := ⟨⟨2, Nat.prime_two⟩⟩
  have h : ∃ᶠ p : PrimeIndex in atTop, ∃ b : Fin q, p.val ≡ b.val [MOD q] :=
    Frequently.of_forall fun p => ⟨⟨_, Nat.mod_lt _ hq⟩, (Nat.mod_modEq p.val q).symm⟩
  obtain ⟨b, hb⟩ := frequently_exists.mp h
  exact ⟨b.val, hb⟩

/-- Inserting `q` copies of one digit preserves a relation on one residue class
at precisely the original threshold. -/
theorem insert_power_progression (s : Finset ι) (F C : ι → ℕ → ℚ) (q a : ℕ) (hq : 0 < q)
    (hs : ∀ i ∈ s, SplitsFrom N (F i) (C i))
    (hz : ∀ n, N ≤ n → n ≡ a [MOD q] → ∑ i ∈ s, F i n = 0)
    (r : ℕ) (hr : N ≤ r) (ha : r ≡ a [MOD q]) (m : ℕ) :
    ∑ i ∈ s, F i r * C i m ^ q = 0 := by
  obtain ⟨b, hb⟩ := recurring_prime_class q hq
  have step (k n : ℕ) (hn : N ≤ n) (hc : n + k * (b * m) ≡ a [MOD q]) :
      ∑ i ∈ s, F i n * C i m ^ k = 0 := by
    induction k generalizing n with
    | zero => simpa using hz n hn (by simpa using hc)
    | succ k ih =>
      apply eq_zero_of_frequent_agree
      have hev := (eventually_all_finset s).mpr fun i hi =>
        (hs i hi).mul_const (C i m ^ k) n hn m
      refine (hb.and_eventually hev).mono ?_
      rintro p ⟨hp, he⟩
      have hnext : n + p.val * m + k * (b * m) ≡ a [MOD q] := by
        apply (((hp.mul_right m).add_left n).add_right _).trans
        rw [Nat.add_assoc, Nat.add_comm (b * m), ← Nat.succ_mul]
        exact hc
      rw [← ih (n + p.val * m) (hn.trans (Nat.le_add_right ..)) hnext]
      apply Agree.sum
      intro i hi
      simpa only [pow_succ, mul_assoc] using he i hi
  apply step q r hr
  rw [Nat.add_comm]
  exact Nat.ModEq.modulus_mul_add.trans ha

/-- Without a sign restriction, group by the entire sequence of `q`th powers. -/
theorem group_power_progression (s : Finset ι) (F C : ι → ℕ → ℚ) (q a : ℕ) (hq : 0 < q)
    (hs : ∀ i ∈ s, SplitsFrom N (F i) (C i))
    (hz : ∀ n, N ≤ n → n ≡ a [MOD q] → ∑ i ∈ s, F i n = 0) (z : ℕ → ℚ) :
    ∀ n, N ≤ n → n ≡ a [MOD q] →
      ∑ i ∈ s with (fun m => C i m ^ q) = z, F i n = 0 := by
  induction s using Finset.eraseInduction generalizing F with
  | _ s ih =>
    by_cases hall : ∀ i ∈ s, (fun m => C i m ^ q) = z
    · rw [Finset.filter_true_of_mem hall]
      exact hz
    push Not at hall
    obtain ⟨j, hj, hne⟩ := hall
    obtain ⟨m, hm⟩ := Function.ne_iff.mp hne
    let G (i : ι) (n : ℕ) := F i n * (C i m ^ q - C j m ^ q)
    have hG (i : ι) (hi : i ∈ s.erase j) : SplitsFrom N (G i) (C i) :=
      (hs i (Finset.mem_of_mem_erase hi)).mul_const _
    have hzG (n : ℕ) (hn : N ≤ n) (ha : n ≡ a [MOD q]) : ∑ i ∈ s.erase j, G i n = 0 := by
      calc
        _ = ∑ i ∈ s, G i n := by
          simpa [G] using Finset.sum_erase_add _ (fun i => G i n) hj
        _ = 0 := by
          simp only [G, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
            insert_power_progression s F C q a hq hs hz n hn ha m, hz n hn ha,
            zero_mul, sub_zero]
    intro n hn ha
    apply (mul_eq_zero_iff_right (sub_ne_zero.mpr hm.symm)).mp
    rw [Finset.sum_mul]
    have heq : (s.erase j).filter (fun i => (fun t => C i t ^ q) = z) =
        s.filter (fun i => (fun t => C i t ^ q) = z) := by
      rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp [hne])]
    have ht := ih j hj G hG hzG n hn ha
    rw [heq] at ht
    refine (Finset.sum_congr rfl fun i hi => ?_).trans ht
    exact congrArg (fun x => F i n * (x - C j m ^ q)) (congrFun (Finset.mem_filter.mp hi).2 m).symm

private theorem group_of_pow_inj (s : Finset ι) (F C : ι → ℕ → ℚ) (q a : ℕ) (hq : 0 < q)
    (hs : ∀ i ∈ s, SplitsFrom N (F i) (C i))
    (hinj : ∀ i ∈ s, ∀ j ∈ s, ∀ m, C i m ^ q = C j m ^ q → C i m = C j m)
    (hz : ∀ n, N ≤ n → n ≡ a [MOD q] → ∑ i ∈ s, F i n = 0) (z : ℕ → ℚ) :
    ∀ n, N ≤ n → n ≡ a [MOD q] → ∑ i ∈ s with C i = z, F i n = 0 := by
  by_cases h : ∃ j ∈ s, C j = z
  · obtain ⟨j, hj, rfl⟩ := h
    have hf : s.filter (fun i => C i = C j) =
        s.filter (fun i => (fun m => C i m ^ q) = fun m => C j m ^ q) :=
      Finset.filter_congr fun i hi => ⟨fun he => by rw [he],
        fun he => funext fun m => hinj i hi j hj m (congrFun he m)⟩
    rw [hf]
    exact group_power_progression s F C q a hq hs hz _
  · push Not at h
    intro n _ _
    rw [Finset.filter_false_of_mem h, Finset.sum_empty]

/-- Nonnegative signatures can be separated on every arithmetic progression. -/
theorem group_progression (s : Finset ι) (F C : ι → ℕ → ℚ) (q a : ℕ) (hq : 0 < q)
    (hs : ∀ i ∈ s, SplitsFrom N (F i) (C i))
    (hnn : ∀ i ∈ s, ∀ m, 0 ≤ C i m)
    (hz : ∀ n, N ≤ n → n ≡ a [MOD q] → ∑ i ∈ s, F i n = 0) (z : ℕ → ℚ) :
    ∀ n, N ≤ n → n ≡ a [MOD q] → ∑ i ∈ s with C i = z, F i n = 0 :=
  group_of_pow_inj s F C q a hq hs
    (fun i hi j hj m => (pow_left_inj₀ (hnn i hi m) (hnn j hj m) hq.ne').mp) hz z

/-- For an odd step, even signed rational signatures are separated. -/
theorem group_odd_progression (s : Finset ι) (F C : ι → ℕ → ℚ) (q a : ℕ) (hq : Odd q)
    (hs : ∀ i ∈ s, SplitsFrom N (F i) (C i))
    (hz : ∀ n, N ≤ n → n ≡ a [MOD q] → ∑ i ∈ s, F i n = 0) (z : ℕ → ℚ) :
    ∀ n, N ≤ n → n ≡ a [MOD q] → ∑ i ∈ s with C i = z, F i n = 0 :=
  group_of_pow_inj s F C q a hq.pos hs (fun _ _ _ _ _ => hq.pow_inj.mp) hz z

end Martin.SplitsFrom
