import Martin.Laurent
import Martin.Residue
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic

/-!
# A weak Lucas congruence with a numerator

For fixed Laurent polynomials A and B, the constant term of A B^p reduces
to the product of their constant terms for every sufficiently large prime p.
Only one nonzero coordinate per nonzero exponent of A needs to be bounded.
The number of coordinates need not be fixed across applications.
-/

noncomputable section

open Filter AddMonoidAlgebra

namespace Martin

variable {σ : Type*}

private theorem eventually_lift (f : Laurent σ) :
    ∀ᶠ p : PrimeIndex in atTop, ∃ F : AddMonoidAlgebra (regularAt p) (σ → ℤ),
      mapRingHom _ (regularAt p).subtype F = f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact Eventually.of_forall fun _ => ⟨0, map_zero _⟩
  | add x y hx hy =>
    filter_upwards [hx, hy] with p hp hq
    obtain ⟨X, e⟩ := hp
    obtain ⟨Y, d⟩ := hq
    exact ⟨X + Y, by rw [map_add, e, d]⟩
  | single v a =>
    filter_upwards [eventually_regular a] with p hp
    exact ⟨single v ⟨a, hp⟩, mapRingHom_single ..⟩

private theorem avoid_dilate (u : σ → ℤ) :
    ∀ᶠ p : PrimeIndex in atTop, ∀ v : σ → ℤ, v ≠ 0 → u ≠ -(p.val • v) := by
  by_cases hu : u = 0
  · subst u
    refine Eventually.of_forall fun p v hv h => hv (funext fun j => ?_)
    have e := congrFun h j
    simpa [nsmul_eq_mul, p.property.ne_zero] using e.symm
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  filter_upwards [eventually_prime_gt (u j).natAbs] with p hp
  intro v _ e
  have hd : (p.val : ℤ) ∣ u j := by
    rw [e, Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul]
    exact dvd_neg.mpr (dvd_mul_right ..)
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hj) (Int.natCast_dvd.mp hd))

theorem eventually_isolated (f : Laurent σ) :
    ∀ᶠ p : PrimeIndex in atTop, ∀ v : σ → ℤ, v ≠ 0 → f.coeff (-(p.val • v)) = 0 := by
  have avoid := (eventually_all_finset f.coeff.support).mpr (fun u _ => avoid_dilate u)
  filter_upwards [avoid] with p hp
  intro v hv
  exact Finsupp.notMem_support_iff.mp fun h => hp _ h v hv rfl

/-- Mixed constant term in prime characteristic, with just the necessary
support isolation on the first factor. -/
theorem coeff_mul_pow_prime (p : PrimeIndex) (A B : AddMonoidAlgebra (ZMod p.val) (σ → ℤ))
    (ha : ∀ v : σ → ℤ, v ≠ 0 → A.coeff (-(p.val • v)) = 0) :
    (A * B ^ p.val).coeff 0 = A.coeff 0 * B.coeff 0 := by
  classical
  have h0 : (p.val : AddMonoidAlgebra (ZMod p.val) (σ → ℤ)) = 0 := by
    rw [← map_natCast (singleZeroRingHom : ZMod p.val →+* AddMonoidAlgebra _ (σ → ℤ)),
        CharP.cast_eq_zero (ZMod p.val) p.val, map_zero]
  induction B using AddMonoidAlgebra.induction_linear with
  | zero => simp [zero_pow p.property.ne_zero]
  | add B C hb hc =>
    rw [add_pow_prime_eq' p.property, h0, zero_mul, add_zero, mul_add, coeff_add,
        Finsupp.add_apply, hb, hc, coeff_add, Finsupp.add_apply, mul_add]
  | single v z =>
    rw [single_pow, ZMod.pow_card, coeff_mul_single_apply, zero_add,
        coeff_single, Finsupp.single_apply]
    by_cases hv : v = 0
    · simp [hv]
    · rw [ha v hv, ite_eq_right hv, zero_mul, mul_zero]

/-- The prime may be chosen after both factors have been fixed. -/
theorem mixed_lucas (f g : Laurent σ) :
    ∀ᶠ p : PrimeIndex in atTop, Agree p (ct (f * g ^ p.val)) (ct f * ct g) := by
  filter_upwards [eventually_isolated f, eventually_lift f, eventually_lift g] with p ha hf hg
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  refine ⟨(F * G ^ p.val).coeff 0, F.coeff 0 * G.coeff 0, ?_, ?_, ?_⟩
  · rw [ct, ← map_pow, ← map_mul, coeff_mapRingHom]
    rfl
  · simp [ct]
  · let π := mapRingHom (σ → ℤ) (residue p)
    have hiso : ∀ v : σ → ℤ, v ≠ 0 → (π F).coeff (-(p.val • v)) = 0 := by
      intro v hv
      have hz : F.coeff (-(p.val • v)) = 0 := by
        apply Subtype.ext
        simpa using ha v hv
      simp only [π, coeff_mapRingHom, hz, map_zero]
    rw [map_mul, ← coeff_mapRingHom, map_mul, map_pow, coeff_mul_pow_prime p _ _ hiso,
      coeff_mapRingHom, coeff_mapRingHom]

/-- Separating the two digits at a fixed index, with arbitrary numerator and shift. -/
theorem shifted_lucas (f b : Laurent σ) (k r m : ℕ) (hk : k ≤ r) :
    ∀ᶠ p : PrimeIndex in atTop, Agree p (ct (b * f ^ (r + p.val * m - k)))
      (ct (b * f ^ (r - k)) * moments f m) := by
  filter_upwards [mixed_lucas (b * f ^ (r - k)) (f ^ m)] with p hp
  rw [show r + p.val * m - k = r - k + m * p.val by rw [Nat.mul_comm m]; omega,
    pow_add, pow_mul, ← mul_assoc]
  exact hp

theorem moments_lucas (f : Laurent σ) (r m : ℕ) :
    ∀ᶠ p : PrimeIndex in atTop, Agree p (moments f (r + p.val * m))
      (moments f r * moments f m) := by
  simpa only [moments, one_mul, Nat.sub_zero] using shifted_lucas f 1 0 r m (Nat.zero_le _)

end Martin
