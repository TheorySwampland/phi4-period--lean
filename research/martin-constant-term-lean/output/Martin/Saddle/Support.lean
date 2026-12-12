import Martin.Saddle.Graph
import Martin.Saddle.Sparse
import Martin.Saddle.Project
import Martin.Bound

/-!
# Signed coordinate steps in every primitive chart

A complementary tree pair contributes the origin. Replacing the label b by
a parallel copy of a, packing the modified graph, and projecting both trees
back supplies the exponent b − a in the original variables. Taking either
edge as the fixed parameter realizes both signs of each free coordinate.
-/

open ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Classical

namespace Martin.Saddle

variable {V E : Type*} [Finite V] [Finite E]

/-- The full exponent support contains every directed difference of actual
edge coordinates, including the zero difference. -/
theorem exists_pair_difference (G : Graph V E) (hG : IsPrimitiveCompletion G)
    (v : G.vertexSet) (a b : (G.deleteVerts {v.val}).edgeSet) :
    ∃ T : Fin (2 * 1) → Tree (G.deleteVerts {v.val}),
      tupleExponent T = axis b.val - axis a.val := by
  by_cases hab : a.val = b.val
  · rw [hab, sub_self]
    obtain ⟨A, B, hd, hu⟩ := complementary_trees_deletion G hG v
    have h := balanced_pair A B hd hu (r := 1) {0} (Finset.card_singleton _)
    exact ⟨_, (tupleExponent_eq_zero_iff _).mpr h⟩
  · obtain ⟨A, B, hd, hu⟩ :=
      exists_replace_trees G hG v a.val b.val a.property b.property hab
    obtain ⟨T, hT⟩ :=
      project_pair (G.deleteVerts {v.val}) a.val b.val a.property b.property hab A B hd hu
    exact ⟨T, funext hT⟩

theorem rich_steps (G : Graph V E) (hG : IsPrimitiveCompletion G)
    (v : G.vertexSet) (e : (G.deleteVerts {v.val}).edgeSet) :
    Rich (steps (G.deleteVerts {v.val}) e) := by
  constructor
  · obtain ⟨T, hT⟩ := exists_pair_difference G hG v e e
    exact ⟨T, by rw [steps, hT, sub_self, map_zero]⟩
  · intro i
    obtain ⟨T, hT⟩ := exists_pair_difference G hG v e ⟨i.val, i.property.1⟩
    refine ⟨T, ?_⟩
    rw [steps, hT]
    funext j
    change axis i.val j.val - axis e.val j.val = axis i j
    simp [axis, j.property.2, Subtype.ext_iff]
  · intro i
    obtain ⟨T, hT⟩ := exists_pair_difference G hG v ⟨i.val, i.property.1⟩ e
    refine ⟨T, ?_⟩
    rw [steps, hT]
    funext j
    change axis e.val j.val - axis i.val j.val = -(axis i j)
    simp [axis, j.property.2, Subtype.ext_iff]

end Martin.Saddle
