import Martin.Residue
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Basic

/-!
# Separation by a whole sequence

A relation valid from N on can be multiplied termwise by any fixed digit of
the respective signature. To extract a fibre, select one index outside it,
multiply by the difference of a distinguishing digit and that index's value,
then erase the index. On the desired fibre this acts by a nonzero scalar.
No bound on the separating digits enters the statement.
-/

open Filter
open scoped Classical

namespace Martin

/-- A weak Lucas rule. The prime bound can depend on both digits. -/
def SplitsFrom (N : ℕ) (f c : ℕ → ℚ) : Prop :=
  ∀ r, N ≤ r → ∀ m : ℕ, ∀ᶠ p : PrimeIndex in atTop,
    Agree p (f (r + p.val * m)) (f r * c m)

namespace SplitsFrom

variable {N : ℕ} {f c : ℕ → ℚ}

theorem mul_const (h : SplitsFrom N f c) (q : ℚ) :
    SplitsFrom N (fun n => f n * q) c := by
  intro r hr m
  filter_upwards [h r hr m, eventually_regular q] with p hp hq
  exact (mul_right_comm (f r) (c m) q) ▸ hp.mul (Agree.refl hq)

theorem mul_eval (h : SplitsFrom N f c) (P : Polynomial ℚ) :
    SplitsFrom N (fun n => P.eval ↑n * f n) c := by
  intro r hr m
  filter_upwards [eventually_eval P r m, h r hr m] with p hp hf
  rw [mul_assoc]
  exact hp.mul hf

variable {ι : Type*}

/-- One digit of the signature can be inserted at any position of the tail. -/
theorem insert_digit (s : Finset ι) (F C : ι → ℕ → ℚ)
    (hs : ∀ i ∈ s, SplitsFrom N (F i) (C i))
    (hz : ∀ n, N ≤ n → ∑ i ∈ s, F i n = 0)
    (r : ℕ) (hr : N ≤ r) (m : ℕ) :
    ∑ i ∈ s, F i r * C i m = 0 := by
  apply eq_zero_of_agree
  have he := (eventually_all_finset s).mpr (fun i hi => hs i hi r hr m)
  filter_upwards [he] with p hp
  rw [← hz (r + p.val * m) (hr.trans (Nat.le_add_right ..))]
  exact Agree.sum hp

/-- Every fibre vanishes on the same tail, simultaneously, including when
the target sequence is not attained by any member of the family. -/
theorem group (s : Finset ι) (F C : ι → ℕ → ℚ)
    (hs : ∀ i ∈ s, SplitsFrom N (F i) (C i))
    (hz : ∀ n, N ≤ n → ∑ i ∈ s, F i n = 0) (z : ℕ → ℚ) :
    ∀ n, N ≤ n → ∑ i ∈ s with C i = z, F i n = 0 := by
  induction s using Finset.eraseInduction generalizing F with
  | _ s ih =>
    by_cases hall : ∀ i ∈ s, C i = z
    · rw [Finset.filter_true_of_mem hall]
      exact hz
    push Not at hall
    obtain ⟨j, hj, hne⟩ := hall
    obtain ⟨m, hm⟩ := Function.ne_iff.mp hne
    let F' (i : ι) (n : ℕ) := F i n * (C i m - C j m)
    have hd (i : ι) (hi : i ∈ s.erase j) : SplitsFrom N (F' i) (C i) :=
      (hs i (Finset.mem_of_mem_erase hi)).mul_const _
    have hz' (n : ℕ) (hn : N ≤ n) : ∑ i ∈ s.erase j, F' i n = 0 := by
      calc
        _ = ∑ i ∈ s, F' i n := by
          simpa [F'] using Finset.sum_erase_add _ (fun i => F' i n) hj
        _ = 0 := by
          simp only [F', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
            insert_digit s F C hs hz n hn m, hz n hn, zero_mul, sub_zero]
    intro n hn
    apply (mul_eq_zero_iff_right (sub_ne_zero.mpr hm.symm)).mp
    rw [Finset.sum_mul]
    have heq : (s.erase j).filter (fun i => C i = z) = s.filter (fun i => C i = z) := by
      rw [Finset.filter_erase, Finset.erase_eq_of_notMem (by simp [hne])]
    have ht := ih j hj F' hd hz' n hn
    rw [heq] at ht
    exact (Finset.sum_congr rfl fun i hi => by
      simp only [F', (Finset.mem_filter.mp hi).2]).trans ht

end SplitsFrom
end Martin
