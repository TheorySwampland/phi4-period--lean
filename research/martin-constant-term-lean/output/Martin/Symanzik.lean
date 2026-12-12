import Martin.Laurent
import Martin.Tuple
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Abel

/-!
# Symanzik powers and balanced tree tuples

We use every edge coordinate. A variable outside the actual edge set of the graph
never occurs. With the complement convention of the Atlas definition, the exponent
of an edge in a tuple term is `r` minus its number of occurrences in the trees.
This implements the coefficient extraction in Panzer–Yeats, Corollary 5.20,
without a hypothesis on the graph's connectivity or on the number of edges.
-/

noncomputable section
open AddMonoidAlgebra (single)
open scoped Classical Graph

namespace Martin

variable {V E : Type*}

/-- The exponent vector of the product of all actual edge variables. -/
def edgeVector (H : Graph V E) (e : E) : ℤ := if e ∈ H.edgeSet then 1 else 0

variable [Finite V]

/-- Indicator of the edges of a single spanning tree. -/
def treeVector {H : Graph V E} (T : Tree H) (e : E) : ℤ :=
  if e ∈ T.val then 1 else 0

/-- The first Symanzik polynomial, using complementary edges. -/
def psi [Finite E] (H : Graph V E) : Laurent E :=
  letI := Fintype.ofFinite E
  ∑ T : Tree H, single (edgeVector H - treeVector T) 1

/-- The Laurent polynomial Ψ² divided by the product of all edge variables. -/
def phi [Finite E] (H : Graph V E) : Laurent E :=
  psi H ^ 2 * single (-edgeVector H) 1

/-- The net exponent vector contributed by an ordered tuple. -/
def tupleExponent {H : Graph V E} {r : ℕ} (T : Fin (2 * r) → Tree H) : E → ℤ :=
  r • edgeVector H - ∑ i, treeVector (T i)

theorem psi_eq_sum [Fintype E] (H : Graph V E) :
    psi H = ∑ T : Tree H, single (edgeVector H - treeVector T) 1 := by
  unfold psi
  rw [Subsingleton.elim (Fintype.ofFinite E) ‹Fintype E›]

private theorem exponent_sum {H : Graph V E} {r : ℕ} (T : Fin (2 * r) → Tree H) :
    (∑ i, (edgeVector H - treeVector (T i))) + r • (-edgeVector H) = tupleExponent T := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    mul_smul, two_smul, smul_neg, tupleExponent]
  abel

/-- Expanding all factors independently retains the order and possible repetition
of the trees. Each tuple contributes coefficient one. -/
theorem phi_pow [Fintype E] (H : Graph V E) (r : ℕ) :
    phi H ^ r = ∑ T : Fin (2 * r) → Tree H, single (tupleExponent T) 1 := by
  rw [phi, mul_pow, ← pow_mul, psi_eq_sum, Fintype.sum_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one, AddMonoidAlgebra.single_pow,
    one_pow, AddMonoidAlgebra.single_mul_single, mul_one, exponent_sum]

theorem tupleExponent_apply {H : Graph V E} {r : ℕ} (T : Fin (2 * r) → Tree H)
    {e : E} (he : e ∈ H.edgeSet) :
    tupleExponent T e = (r : ℤ) - (Nat.card (Occ T e) : ℤ) := by
  simp [tupleExponent, edgeVector, treeVector, he, Finset.sum_apply, nsmul_eq_mul,
    Occ, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem tupleExponent_of_notMem {H : Graph V E} {r : ℕ} (T : Fin (2 * r) → Tree H)
    {e : E} (he : e ∉ H.edgeSet) :
    tupleExponent T e = 0 := by
  have ht : ∀ i, e ∉ (T i).val := fun i h => he ((T i).property.1 h)
  simp [tupleExponent, edgeVector, treeVector, he, Finset.sum_apply, ht]

theorem tupleExponent_eq_zero_iff {H : Graph V E} {r : ℕ} (T : Fin (2 * r) → Tree H) :
    tupleExponent T = 0 ↔ Balanced T := by
  constructor
  · intro ht e he
    have h := congrFun ht e
    simp only [tupleExponent_apply T he, Pi.zero_apply, sub_eq_zero, Nat.cast_inj] at h
    exact h.symm
  · intro ht
    funext e
    by_cases he : e ∈ H.edgeSet
    · rw [tupleExponent_apply T he, ht e he, sub_self, Pi.zero_apply]
    · exact tupleExponent_of_notMem T he

/-- The constant term counts exactly the balanced tuples. Includes the empty
tuple at `r = 0`, for which the answer is one. -/
theorem moments_phi [Finite E] (H : Graph V E) (r : ℕ) :
    moments (phi H) r = (tupleCount H r : ℚ) := by
  let := Fintype.ofFinite E
  rw [moments, phi_pow, ct, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, tupleExponent_eq_zero_iff]
  rw [Finset.sum_boole, tupleCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

end Martin
