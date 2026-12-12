import Martin.Packing
import Martin.Saddle.Replace

/-!
# Strict sparsity and parallel replacement

Every nontrivial proper vertex subset of a decompletion has slack of at
least one edge in the two-forest bound. Indeed the two shores in the original
completion both have size at least two, so the primitive cut condition rules
out equality. Changing the endpoints of one edge can use at most this slack.
-/

open ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Classical Graph

namespace Martin.Saddle

variable {V E : Type*} [Finite V] [Finite E]

/-- The four-edge cut equality condition gives a strict bound for all proper
subsets of the decompletion containing at least two vertices. -/
theorem strict_sparse_deletion (G : Graph V E) (hG : IsPrimitiveCompletion G) (v : G.vertexSet)
    (S : Set V) (hs : 2 ≤ S.ncard) (hS : S ⊂ (G.deleteVerts {v.val}).vertexSet) :
    ((G.deleteVerts {v.val}).induce S).edgeSet.ncard < 2 * (S.ncard - 1) := by
  have hlt := Set.ncard_lt_ncard hS
  rw [vertex_deletion G hG v] at hlt
  rw [Graph.vertexSet_deleteVerts] at hS
  have hsub := hS.1.trans Set.sdiff_subset
  have hshore : IsShore G S :=
    ⟨(Set.ncard_pos (Set.toFinite S)).mp (by omega), hsub, fun h => (hS.1 (h v.property)).2 rfl⟩
  obtain ⟨hlow, heq⟩ := hG.2.2 S hshore
  have hcut : 4 < (G.edgeCut S).ncard := by
    have hsum := Set.ncard_sdiff_add_ncard_of_subset hsub
    exact lt_of_le_of_ne hlow fun h => by rcases heq h.symm with h₁ | h₂ <;> omega
  have hdeg := degree_cut G hG S hsub
  have hinc : E((G.deleteVerts {v.val}).induce S) ⊆ E(G.induce S) := by
    rintro e ⟨x, y, hxy, hx, hy⟩
    exact ⟨x, y, hxy.mono Graph.deleteVerts_le, hx, hy⟩
  exact (Set.ncard_mono hinc).trans_lt (by omega)

omit [Finite V] in
private theorem replace_induce_bound (H : Graph V E) (a b : E) (S : Set V) :
    ((replace H a b).induce S).edgeSet.ncard ≤ (H.induce S).edgeSet.ncard + 1 := by
  refine (Set.ncard_mono ?_).trans (Set.ncard_insert_le b _)
  intro e he
  rw [mem_replace_induce_iff] at he
  by_cases h : e = b
  · exact Or.inl h
  · exact Or.inr (by rwa [ite_eq_right h] at he)

/-- Replacing the edge labelled b by a parallel copy of a preserves the
existence of a partition into two spanning trees, with both labels retained. -/
theorem exists_replace_trees (G : Graph V E) (hG : IsPrimitiveCompletion G) (v : G.vertexSet)
    (a b : E) (ha : a ∈ (G.deleteVerts {v.val}).edgeSet)
    (hb : b ∈ (G.deleteVerts {v.val}).edgeSet) (_hab : a ≠ b) :
    let H := replace (G.deleteVerts {v.val}) a b
    ∃ A B : Tree H, Disjoint A.val B.val ∧ (↑(A.val ∪ B.val) : Set E) = H.edgeSet := by
  let D := G.deleteVerts {v.val}
  let H := replace D a b
  have hE : H.edgeSet.ncard = 2 * (H.vertexSet.ncard - 1) := by
    unfold H D
    rw [replace_edgeSet _ a b ha hb, replace_vertexSet, edge_deletion G hG v,
      vertex_deletion G hG v]
    omega
  refine exists_complementary_trees H ?_ hE ?_
  · apply (Set.ncard_pos (Set.toFinite _)).mp
    change 0 < D.vertexSet.ncard
    rw [vertex_deletion G hG v]
    have := hG.1
    omega
  intro S hs hS
  by_cases hfull : H.vertexSet ⊆ S
  · rw [Set.Subset.antisymm hS hfull, Graph.induce_vertexSet, hE]
  by_cases hn : (H.induce S).edgeSet.Nonempty
  · obtain ⟨e, he⟩ := hn
    have hD : (D.induce S).edgeSet.Nonempty := ⟨_, (mem_replace_induce_iff D a b S e).mp he⟩
    have hmin : 2 ≤ S.ncard := by
      have hpos : 0 < (D.induce S).edgeSet.ncard := hD.ncard_pos
      have hbound := sparse_deletion G hG v S hs hS
      change (D.induce S).edgeSet.ncard ≤ _ at hbound
      omega
    exact (replace_induce_bound D a b S).trans
      (strict_sparse_deletion G hG v S hmin ⟨hS, hfull⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.ncard_empty]
    exact Nat.zero_le _

end Martin.Saddle
