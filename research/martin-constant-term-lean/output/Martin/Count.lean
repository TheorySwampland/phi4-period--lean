import Martin.Order
import Martin.Lift
import Martin.Symanzik
import Martin.Degree

/-!
# The Martin count and the full Laurent moment sequence

Ordering the blocks of the Atlas partition and independently labelling the copies
of every edge count the same ordered object. Their ratio accounts for both
factorials in Panzer–Yeats, Corollary 5.20. The graph need only have at least
two actual vertices for the counting argument. Primitivity supplies the size
formula after vertex deletion.
-/

open ResearchAtlas.Atlas0025MartinSequenceCompleteness

namespace Martin

variable {V E : Type*} [Finite V] [Finite E]

/-- The raw count uses unordered trees and distinguishable copies of each edge. -/
theorem martin_count (H : Graph V E) (hV : 2 ≤ H.vertexSet.ncard) (r : ℕ) :
    (2 * r).factorial * martinTerm H r = r.factorial ^ H.edgeSet.ncard * tupleCount H r :=
  (orderedCount_eq_martinTerm H hV r).symm.trans (orderedCount_eq_tupleCount H r)

/-- Exact conversion to the constant term of the r-th power of Ψ² / ∏ xₑ. -/
theorem martin_moments (H : Graph V E) (hV : 2 ≤ H.vertexSet.ncard) (r : ℕ) :
    ((2 * r).factorial : ℚ) * (martinTerm H r : ℚ) =
      (r.factorial : ℚ) ^ H.edgeSet.ncard * moments (phi H) r := by
  rw [moments_phi]
  exact_mod_cast martin_count H hV r

theorem deletion_two_le (G : Graph V E) (hG : IsPrimitiveCompletion G) (v : G.vertexSet) :
    2 ≤ (G.deleteVerts {v.val}).vertexSet.ncard := by
  rw [vertex_deletion G hG v]
  have := hG.1
  omega

/-- The edge exponent is twice the loop number of the decompletion. -/
theorem martin_count_deletion (G : Graph V E) (hG : IsPrimitiveCompletion G) (v : G.vertexSet)
    (r : ℕ) :
    (2 * r).factorial * martinTerm (G.deleteVerts {v.val}) r =
      r.factorial ^ (2 * (G.vertexSet.ncard - 2)) * tupleCount (G.deleteVerts {v.val}) r := by
  rw [martin_count _ (deletion_two_le G hG v), edge_deletion G hG v]

/-- The Atlas normalization for every deletion vertex and every copy count. -/
theorem martin_moments_deletion (G : Graph V E) (hG : IsPrimitiveCompletion G)
    (v : G.vertexSet) (r : ℕ) :
    ((2 * r).factorial : ℚ) * (martinTerm (G.deleteVerts {v.val}) r : ℚ) =
      (r.factorial : ℚ) ^ (2 * (G.vertexSet.ncard - 2)) *
        moments (phi (G.deleteVerts {v.val})) r := by
  rw [martin_moments _ (deletion_two_le G hG v), edge_deletion G hG v]

variable {V' E' : Type*} [Finite V'] [Finite E']

/-- Across graph sizes only the ordering factor cancels automatically. -/
theorem martinTerm_eq_iff_weighted_moments_eq (H : Graph V E) (K : Graph V' E')
    (hH : 2 ≤ H.vertexSet.ncard) (hK : 2 ≤ K.vertexSet.ncard) (r : ℕ) :
    martinTerm H r = martinTerm K r ↔
      (r.factorial : ℚ) ^ H.edgeSet.ncard * moments (phi H) r =
      (r.factorial : ℚ) ^ K.edgeSet.ncard * moments (phi K) r := by
  have h : ((2 * r).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← martin_moments H hH, ← martin_moments K hK, mul_right_inj' h, Nat.cast_inj]

/-- Equal edge counts also allow cancellation of the labelling factor. -/
theorem martinTerm_eq_iff_moments_eq (H : Graph V E) (K : Graph V' E')
    (hH : 2 ≤ H.vertexSet.ncard) (hK : 2 ≤ K.vertexSet.ncard)
    (hE : H.edgeSet.ncard = K.edgeSet.ncard) (r : ℕ) :
    martinTerm H r = martinTerm K r ↔ moments (phi H) r = moments (phi K) r := by
  have h : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [martinTerm_eq_iff_weighted_moments_eq H K hH hK, hE, mul_right_inj' (pow_ne_zero _ h)]

end Martin
