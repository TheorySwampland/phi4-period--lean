import Martin.Symanzik
import Martin.Lucas
import Mathlib.Data.Nat.Digits.Defs

/-!
# All-prime Lucas congruences for the balanced tuple count

The exponents in the r-th power lie in the closed cube of radius r. This makes
the mixed congruence valid over the entire first digit range at every prime.
The counts here are the constant terms, before the factorial conversion to raw
Martin terms. In particular no factorial is divided out modulo the prime.
-/

open AddMonoidAlgebra
open scoped Classical

namespace Martin

variable {V E : Type*} [Finite V]

theorem tupleExponent_bound {H : Graph V E} {r : ℕ} (T : Fin (2 * r) → Tree H) (e : E) :
    (tupleExponent T e).natAbs ≤ r := by
  by_cases he : e ∈ H.edgeSet
  · have hc : Nat.card (Occ T e) ≤ 2 * r :=
      (Nat.card_le_card_of_injective (fun i : Occ T e => i.val)
        Subtype.val_injective).trans_eq (Nat.card_fin _)
    rw [tupleExponent_apply T he]
    omega
  · rw [tupleExponent_of_notMem T he]
    exact Nat.zero_le _

variable [Finite E]

/-- No monomial has a coordinate outside the cube, even at inactive edges. -/
theorem phi_pow_coeff_bound (H : Graph V E) (r : ℕ) (u : E → ℤ)
    (hu : (phi H ^ r).coeff u ≠ 0) (e : E) : (u e).natAbs ≤ r := by
  let := Fintype.ofFinite E
  by_contra h
  apply hu
  rw [phi_pow, coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun T _ => ?_
  have ht : tupleExponent T ≠ u := fun eq => h (eq ▸ tupleExponent_bound T e)
  rw [coeff_single, Finsupp.single_apply, ite_eq_right ht]

/-- We can reduce at every prime because the expansion at r = 1 already
exhibits a lift with natural coefficients. Use the same lift for all powers. -/
private theorem lift_phi_nat (H : Graph V E) :
    ∃ F : AddMonoidAlgebra ℕ (E → ℤ), ∀ (n : ℕ) (u : E → ℤ),
      ((F ^ n).coeff u : ℚ) = (phi H ^ n).coeff u := by
  let := Fintype.ofFinite E
  let F : AddMonoidAlgebra ℕ (E → ℤ) :=
    ∑ T : Fin (2 * 1) → Tree H, single (tupleExponent T) 1
  have hF : mapRingHom _ (Nat.castRingHom ℚ) F = phi H := by
    rw [← pow_one (phi H), phi_pow]
    simp only [F, map_sum, mapRingHom_single, map_one]
  refine ⟨F, fun n u => ?_⟩
  rw [← hF, ← map_pow, coeff_mapRingHom]
  rfl

/-- One base-p digit splits off for every prime and every finite multigraph. -/
theorem tupleCount_lucas (H : Graph V E) (p : ℕ) (hp : p.Prime)
    (r : ℕ) (hr : r < p) (m : ℕ) :
    tupleCount H (r + p * m) ≡ tupleCount H r * tupleCount H m [MOD p] := by
  obtain ⟨F, hF⟩ := lift_phi_nat H
  let A := mapRingHom (E → ℤ) (Nat.castRingHom (ZMod p)) F
  have hc (n : ℕ) : (A ^ n).coeff 0 = (tupleCount H n : ZMod p) := by
    have h : (F ^ n).coeff 0 = tupleCount H n :=
      Nat.cast_injective (R := ℚ) ((hF n 0).trans (moments_phi H n))
    unfold A
    rw [← map_pow, coeff_mapRingHom, h]
    rfl
  have hiso : ∀ v : E → ℤ, v ≠ 0 → (A ^ r).coeff (-(p • v)) = 0 := by
    intro v hv
    obtain ⟨e, he⟩ := Function.ne_iff.mp hv
    have hz : (F ^ r).coeff (-(p • v)) = 0 := by
      apply Nat.cast_injective (R := ℚ)
      rw [hF, Nat.cast_zero]
      by_contra hu
      have h := phi_pow_coeff_bound H r _ hu e
      rw [Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul, Int.natAbs_neg,
        Int.natAbs_mul, Int.natAbs_natCast] at h
      exact hr.not_ge ((Nat.le_mul_of_pos_right p (Int.natAbs_pos.mpr he)).trans h)
    unfold A
    rw [← map_pow, coeff_mapRingHom, hz, map_zero]
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ← hc, ← hc, ← hc, pow_add,
    Nat.mul_comm p m, pow_mul]
  exact coeff_mul_pow_prime ⟨p, hp⟩ (A ^ r) (A ^ m) hiso

/-- The simultaneous digit formula, including the empty digit list at zero. -/
theorem tupleCount_digits (H : Graph V E) (p : ℕ) (hp : p.Prime) (n : ℕ) :
    tupleCount H n ≡ ((Nat.digits p n).map (tupleCount H)).prod [MOD p] := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · have h : tupleCount H 0 = 1 := by
        exact_mod_cast ((moments_phi H 0).symm.trans (moments_zero (phi H)))
      rw [hn, h, Nat.digits_zero, List.map_nil, List.prod_nil]
    · have hd := tupleCount_lucas H p hp (n % p) (Nat.mod_lt n hp.pos) (n / p)
      rw [Nat.mod_add_div] at hd
      rw [Nat.digits_eq_cons_digits_div hp.one_lt hn, List.map_cons, List.prod_cons]
      exact hd.trans ((ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt)).mul_left _)

end Martin
