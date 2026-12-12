import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Reduction of rational expressions

We only reduce elements of the subring of rationals with denominator prime to
the modulus. The numerators and exponents may depend on that modulus.
-/

noncomputable section

open Filter

namespace Martin

/-- Ordered by their underlying natural numbers. -/
abbrev PrimeIndex := {n : ℕ // n.Prime}

scoped instance primeFact (p : PrimeIndex) : Fact p.val.Prime := ⟨p.property⟩

theorem eventually_prime_gt (n : ℕ) : ∀ᶠ p : PrimeIndex in atTop, n < p.val := by
  obtain ⟨p, hp, h⟩ := Nat.exists_infinite_primes (n + 1)
  exact (eventually_ge_atTop (⟨p, h⟩ : PrimeIndex)).mono fun _ hq => Nat.lt_of_lt_of_le hp hq

private theorem unitDen {p : PrimeIndex} {a b c : ℕ} (hd : c ∣ a * b)
    (ha : (a : ZMod p.val) ≠ 0) (hb : (b : ZMod p.val) ≠ 0) : (c : ZMod p.val) ≠ 0 := by
  rintro h
  have : ((a * b : ℕ) : ZMod p.val) = 0 :=
    (ZMod.natCast_eq_zero_iff ..).mpr (((ZMod.natCast_eq_zero_iff ..).mp h).trans hd)
  exact mul_ne_zero ha hb (by simpa only [Nat.cast_mul] using this)

/-- The subring where reduction at the prime is defined. -/
def regularAt (p : PrimeIndex) : Subring ℚ where
  carrier := {q | (q.den : ZMod p.val) ≠ 0}
  one_mem' := by simp
  zero_mem' := by simp
  add_mem' {x y} := unitDen (p := p) (Rat.add_den_dvd x y)
  mul_mem' {x y} := unitDen (p := p) (Rat.mul_den_dvd x y)
  neg_mem' {x} hx := by simpa using hx

/-- Coefficient reduction, restricted to its actual domain. -/
def residue (p : PrimeIndex) : regularAt p →+* ZMod p.val where
  toFun x := (x.val : ZMod p.val)
  map_one' := Rat.cast_one
  map_zero' := Rat.cast_zero
  map_add' x y := Rat.cast_add_of_ne_zero (q := x.val) (r := y.val) x.property y.property
  map_mul' x y := Rat.cast_mul_of_ne_zero (p := x.val) (q := y.val) x.property y.property

theorem eventually_regular (a : ℚ) : ∀ᶠ p : PrimeIndex in atTop, a ∈ regularAt p := by
  filter_upwards [eventually_prime_gt a.den] with p hp
  change (a.den : ZMod p.val) ≠ 0
  exact fun h => hp.not_ge <| Nat.le_of_dvd a.den_pos ((ZMod.natCast_eq_zero_iff ..).mp h)

/-- Both inputs have valid reductions, and the two reductions agree. -/
def Agree (p : PrimeIndex) (a b : ℚ) : Prop :=
  ∃ x y : regularAt p, x.val = a ∧ y.val = b ∧ residue p x = residue p y

namespace Agree

variable {p : PrimeIndex} {a b c d : ℚ}

theorem refl (h : a ∈ regularAt p) : Agree p a a :=
  ⟨⟨a,h⟩, ⟨a,h⟩, rfl, rfl, rfl⟩

theorem zero (p : PrimeIndex) : Agree p 0 0 := refl (regularAt p).zero_mem

theorem one (p : PrimeIndex) : Agree p 1 1 := refl (regularAt p).one_mem

theorem add (h : Agree p a b) (k : Agree p c d) : Agree p (a + c) (b + d) := by
  obtain ⟨x,y,rfl,rfl,e⟩ := h
  obtain ⟨u,v,rfl,rfl,f⟩ := k
  exact ⟨x+u,y+v,rfl,rfl,by rw [map_add, map_add, e, f]⟩

theorem mul (h : Agree p a b) (k : Agree p c d) : Agree p (a * c) (b * d) := by
  obtain ⟨x,y,rfl,rfl,e⟩ := h
  obtain ⟨u,v,rfl,rfl,f⟩ := k
  exact ⟨x*u,y*v,rfl,rfl,by rw [map_mul, map_mul, e, f]⟩

theorem pow (h : Agree p a b) (n : ℕ) : Agree p (a ^ n) (b ^ n) := by
  obtain ⟨x,y,rfl,rfl,e⟩ := h
  exact ⟨x^n,y^n,rfl,rfl,by rw [map_pow, map_pow, e]⟩

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → ℚ} (h : ∀ i ∈ s, Agree p (f i) (g i)) :
    Agree p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero p
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem nat {m n : ℕ} (h : (m : ZMod p.val) = n) : Agree p m n :=
  ⟨m,n, by simp, by simp, by simpa only [map_natCast] using h⟩

theorem shift (p : PrimeIndex) (r m : ℕ) : Agree p (↑(r + p.val * m) : ℚ) r :=
  nat (by simp)

theorem factorial_zero {n : ℕ} (h : p.val ≤ n) :
    Agree p (n.factorial : ℚ) 0 := by
  have hz := (ZMod.natCast_eq_zero_iff n.factorial p.val).mpr
    (Nat.dvd_factorial p.property.pos h)
  simpa only [Nat.cast_zero] using nat (p := p) (m := n.factorial) (n := 0) (by simpa)

end Agree

/-- A fixed rational vanishing modulo every sufficiently large prime is zero. -/
theorem eq_zero_of_agree {a : ℚ} (h : ∀ᶠ p : PrimeIndex in atTop, Agree p 0 a) : a = 0 := by
  by_contra ha
  let : Nonempty PrimeIndex := ⟨⟨2, Nat.prime_two⟩⟩
  obtain ⟨p, ⟨x, y, hx, hy, he⟩, hp⟩ := (h.and (eventually_prime_gt a.num.natAbs)).exists
  have hx0 : x = 0 := Subtype.ext hx
  rw [hx0, map_zero] at he
  change (0 : ZMod p.val) = (y.val : ZMod p.val) at he
  have hd : (y.val.den : ZMod p.val) ≠ 0 := y.property
  rw [Rat.cast_def, eq_comm, div_eq_zero_iff, or_iff_left hd, hy,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd] at he
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr ha)) he)

/-- The argument of the polynomial may depend on the prime. Only its coefficients
need be fixed in advance. -/
theorem eventually_eval (P : Polynomial ℚ) (r m : ℕ) :
    ∀ᶠ p : PrimeIndex in atTop, Agree p (P.eval ↑(r + p.val * m)) (P.eval ↑r) := by
  induction P using Polynomial.induction_on' with
  | add P Q ih jh =>
    filter_upwards [ih, jh] with p hp hq
    rw [Polynomial.eval_add, Polynomial.eval_add]
    exact hp.add hq
  | monomial n a =>
    filter_upwards [eventually_regular a] with p ha
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact (Agree.refl ha).mul ((Agree.shift p r m).pow n)

end Martin
