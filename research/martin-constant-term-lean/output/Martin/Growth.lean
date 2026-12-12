import Martin.Bound
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Order.Filter.Cofinite

/-!
# Factorial bounds and recovery of graph size

The central binomial lower bound on balanced tuples cancels the central binomial
part of the ordering factor. The remaining factorial exponent of the raw Martin
term is twice the number of completion vertices minus six. It separates distinct
sizes on every sufficiently large index, independently of any period comparison.
-/

open Filter ResearchAtlas.Atlas0025MartinSequenceCompleteness

namespace Martin

variable {V E : Type*} [Finite V] [Finite E]

private theorem choose_mul_martinTerm (G : Graph V E) (hG : IsPrimitiveCompletion G)
    (v : G.vertexSet) (r : ℕ) :
    (2 * r).choose r * martinTerm (G.deleteVerts {v.val}) r =
      r.factorial ^ (2 * (G.vertexSet.ncard - 3)) * tupleCount (G.deleteVerts {v.val}) r := by
  have hfact : (2 * r).factorial = r.factorial ^ 2 * (2 * r).choose r := by
    rw [Nat.mul_comm (r.factorial ^ 2), pow_two, ← Nat.mul_assoc, two_mul,
      Nat.add_choose_mul_factorial_mul_factorial]
  have he : 2 * (G.vertexSet.ncard - 2) = 2 + 2 * (G.vertexSet.ncard - 3) := by
    have := hG.1
    omega
  have h := martin_count_deletion G hG v r
  rw [hfact, he, pow_add, Nat.mul_assoc, Nat.mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.factorial_pos r) 2) h

/-- A uniform lower bound supplied by even a single complementary tree pair. -/
theorem factorial_pow_le_martinTerm (G : Graph V E) (hG : IsPrimitiveCompletion G)
    (v : G.vertexSet) (r : ℕ) :
    r.factorial ^ (2 * (G.vertexSet.ncard - 3)) ≤ martinTerm (G.deleteVerts {v.val}) r := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (show r ≤ 2 * r by omega))
  rw [choose_mul_martinTerm G hG v r, Nat.mul_comm ((2 * r).choose r)]
  exact Nat.mul_le_mul_left _ (choose_le_tupleCount_deletion G hG v r)

/-- The error factor relative to the lower bound is at most exponential in r. -/
theorem martinTerm_le_factorial_pow_mul (G : Graph V E) (hG : IsPrimitiveCompletion G)
    (v : G.vertexSet) (r : ℕ) :
    martinTerm (G.deleteVerts {v.val}) r ≤ r.factorial ^ (2 * (G.vertexSet.ncard - 3)) *
      (Nat.card (Tree (G.deleteVerts {v.val}))) ^ (2 * r) := by
  calc
    _ ≤ (2 * r).choose r * martinTerm (G.deleteVerts {v.val}) r :=
      Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega))
    _ = _ := choose_mul_martinTerm G hG v r
    _ ≤ _ := Nat.mul_le_mul_left _ (tupleCount_le _ r)

variable {V' E' : Type*} [Finite V'] [Finite E']

/-- The larger completion has strictly larger raw Martin terms on an entire tail. -/
theorem martinTerm_eventually_lt (G : Graph V E) (hG : IsPrimitiveCompletion G)
    (v : G.vertexSet) (K : Graph V' E') (hK : IsPrimitiveCompletion K) (w : K.vertexSet)
    (hlt : G.vertexSet.ncard < K.vertexSet.ncard) :
    ∀ᶠ r : ℕ in atTop, martinTerm (G.deleteVerts {v.val}) r < martinTerm (K.deleteVerts {w.val}) r := by
  have hexp : 2 * (G.vertexSet.ncard - 3) + 1 ≤ 2 * (K.vertexSet.ncard - 3) := by
    have := hG.1
    omega
  filter_upwards [Nat.eventually_pow_lt_factorial_sub
    ((Nat.card (Tree (G.deleteVerts {v.val}))) ^ 2) 0] with r hr
  rw [Nat.sub_zero, ← pow_mul] at hr
  calc
    _ ≤ _ := martinTerm_le_factorial_pow_mul G hG v r
    _ < r.factorial ^ (2 * (G.vertexSet.ncard - 3)) * r.factorial :=
      Nat.mul_lt_mul_of_pos_left hr (pow_pos (Nat.factorial_pos r) _)
    _ = r.factorial ^ (2 * (G.vertexSet.ncard - 3) + 1) := (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (Nat.factorial_pos r) hexp
    _ ≤ _ := factorial_pow_le_martinTerm K hK w r

/-- Infinitely many equal raw terms force equal completion sizes. -/
theorem vertex_eq_of_infinite_martinTerm_eq (G : Graph V E) (hG : IsPrimitiveCompletion G)
    (v : G.vertexSet) (K : Graph V' E') (hK : IsPrimitiveCompletion K) (w : K.vertexSet)
    (h : Set.Infinite {r : ℕ |
        martinTerm (G.deleteVerts {v.val}) r = martinTerm (K.deleteVerts {w.val}) r}) :
    G.vertexSet.ncard = K.vertexSet.ncard := by
  rw [← Nat.frequently_atTop_iff_infinite] at h
  rcases lt_trichotomy G.vertexSet.ncard K.vertexSet.ncard with hlt | he | hgt
  · obtain ⟨r, heq, hr⟩ := (h.and_eventually (martinTerm_eventually_lt G hG v K hK w hlt)).exists
    exact (hr.ne heq).elim
  · exact he
  · obtain ⟨r, heq, hr⟩ := (h.and_eventually (martinTerm_eventually_lt K hK w G hG v hgt)).exists
    exact (hr.ne heq.symm).elim

end Martin
