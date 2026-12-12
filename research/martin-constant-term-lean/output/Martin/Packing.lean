import Martin.Degree
import Martin.Partition
import Martin.RankBound

/-!
# Complementary spanning trees

For any graph tight in the two-forest sparsity bound, partition its edges
using the rank of the potential equations. Both pieces saturate the rank
bound, hence they meet every proper cut. This applies to every allowed
vertex deletion in Atlas #25.
-/

open ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Classical Graph

namespace Martin

variable {V E : Type*} [Finite V] [Finite E]

/-- Two complementary trees from the induced-subgraph bounds, for multigraphs
with their original edge labels. -/
theorem exists_complementary_trees (H : Graph V E) (hV : H.vertexSet.Nonempty)
    (hE : H.edgeSet.ncard = 2 * (H.vertexSet.ncard - 1))
    (hs : ∀ S : Set V, S.Nonempty → S ⊆ H.vertexSet →
      (H.induce S).edgeSet.ncard ≤ 2 * (S.ncard - 1)) :
    ∃ A B : Tree H, Disjoint A.val B.val ∧ (↑(A.val ∪ B.val) : Set E) = H.edgeSet := by
  let s := (Set.toFinite H.edgeSet).toFinset
  have hsE : (s : Set E) = H.edgeSet := Set.Finite.coe_toFinset _
  have hbound (a : Finset E) (ha : a ⊆ s) : a.card ≤ 2 * edgeRank H a :=
    card_le_twice_edgeRank H hs a (by rw [← hsE]; exact ha)
  obtain ⟨a, b, hd, hu, ha, hb⟩ := partition_two s (edgeRank H) (edgeRank_mono H)
    (edgeRank_submodular H) hbound
  have hcover : (↑(a ∪ b) : Set E) = H.edgeSet := by rw [hu, hsE]
  have hcard : a.card + b.card = 2 * (H.vertexSet.ncard - 1) := by
    rw [← Finset.card_union_of_disjoint hd, ← Set.ncard_coe_finset, hcover, hE]
  have hA := edgeRank_le H hV a
  have hB := edgeRank_le H hV b
  have hpos : 0 < H.vertexSet.ncard := hV.ncard_pos
  have hta : IsSpanningTree H a := by
    refine ⟨?_, by omega, hits_cuts_of_full_rank H a (by omega)⟩
    rw [← hcover]
    exact Finset.subset_union_left
  have htb : IsSpanningTree H b := by
    refine ⟨?_, by omega, hits_cuts_of_full_rank H b (by omega)⟩
    rw [← hcover]
    exact Finset.subset_union_right
  exact ⟨⟨a, hta⟩, ⟨b, htb⟩, hd, hcover⟩

/-- Every primitive completion admits a complementary tree pair after deleting
any one of its vertices. -/
theorem complementary_trees_deletion (G : Graph V E) (hG : IsPrimitiveCompletion G)
    (v : G.vertexSet) :
    ∃ A B : Tree (G.deleteVerts {v.val}), Disjoint A.val B.val ∧
      (↑(A.val ∪ B.val) : Set E) = (G.deleteVerts {v.val}).edgeSet := by
  apply exists_complementary_trees _ _ _ (sparse_deletion G hG v)
  · apply (Set.ncard_pos (Set.toFinite _)).mp
    rw [vertex_deletion G hG v]
    have := hG.1
    omega
  · rw [edge_deletion G hG v, vertex_deletion G hG v]
    omega

end Martin
