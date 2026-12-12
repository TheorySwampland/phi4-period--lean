import ResearchAtlas.Atlas0025MartinSequenceCompleteness.Definition
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Vertex deletion in a primitive completion

Count the ends in a vertex subset in two ways. The Atlas degree counts a loop twice.
A proper cut has at least four edges, so every nonempty induced subgraph of the
decompletion has at most twice its number of vertices minus two edges.
-/

open ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Classical Graph

namespace Martin

variable {V E : Type*} [Finite V] [Finite E]

private theorem count_subset {A B : Set E} (h : A ⊆ B) :
    A.ncard = ∑ e ∈ (Set.toFinite B).toFinset, if e ∈ A then 1 else 0 := by
  rw [Set.ncard_eq_toFinset_card A, Finset.sum_boole, Nat.cast_id]
  congr 1
  ext e
  simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
  exact ⟨fun he => ⟨h he, he⟩, And.right⟩

omit [Finite E] in
private theorem ends_in_set (G : Graph V E) (S : Set V) (e : E) (he : e ∈ E(G)) :
    (∑ z ∈ (Set.toFinite S).toFinset,
      ((if e ∈ G.incidenceSet z then 1 else 0) + (if e ∈ G.loopSet z then 1 else 0))) =
      2 * (if e ∈ E(G.induce S) then 1 else 0) + (if e ∈ G.edgeCut S then 1 else 0) := by
  obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet he
  have hind : e ∈ E(G.induce S) ↔ x ∈ S ∧ y ∈ S := by
    refine ⟨?_, fun h => ⟨x, y, hxy, h⟩⟩
    rintro ⟨u, v, huv, hu, hv⟩
    rcases hxy.eq_and_eq_or_eq_and_eq huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hu, hv⟩
    · exact ⟨hv, hu⟩
  have hends (z : V) :
      ((if e ∈ G.incidenceSet z then 1 else 0) + (if e ∈ G.loopSet z then 1 else 0)) =
      ((if x = z then 1 else 0) + (if y = z then 1 else 0)) := by
    have hinc : e ∈ G.incidenceSet z ↔ x = z ∨ y = z := by
      constructor
      · intro hz
        exact (Graph.Inc.eq_or_eq_of_isLink hz hxy).imp Eq.symm Eq.symm
      · rintro (rfl | rfl)
        · exact hxy.inc_left
        · exact hxy.inc_right
    have hloop : e ∈ G.loopSet z ↔ x = z ∧ y = z := by
      change G.IsLink e z z ↔ _
      rw [hxy.isLink_iff, or_self]
    by_cases hx : x = z <;> by_cases hy : y = z <;> simp [hinc, hloop, hx, hy]
  simp only [hends, Finset.sum_add_distrib, Finset.sum_ite_eq, Set.Finite.mem_toFinset]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hind, hxy.mem_edgeCut_iff, hx, hy]

/-- Restricted handshaking identity, with no simplicity assumption. -/
theorem degree_sum (G : Graph V E) (S : Set V) (hS : S ⊆ G.vertexSet) :
    (∑ z ∈ (Set.toFinite S).toFinset, ((G.incidenceSet z).ncard + (G.loopSet z).ncard)) =
      2 * (G.induce S).edgeSet.ncard + (G.edgeCut S).ncard := by
  have hloop (z : V) : G.loopSet z ⊆ E(G) :=
    (G.loopSet_subset_incidenceSet z).trans (G.incidenceSet_subset_edgeSet z)
  have hind : E(G.induce S) ⊆ E(G) := (Graph.induce_le hS).edgeSet_mono
  simp_rw [count_subset (G.incidenceSet_subset_edgeSet _), count_subset (hloop _),
    count_subset hind, count_subset G.edgeCut_subset_edgeSet]
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e he => ends_in_set G S e ((Set.toFinite E(G)).mem_toFinset.mp he)

/-- For a 4-regular completion, the internal edge count is fixed by the cut size. -/
theorem degree_cut (G : Graph V E) (hG : IsPrimitiveCompletion G) (S : Set V)
    (hS : S ⊆ G.vertexSet) :
    2 * (G.induce S).edgeSet.ncard + (G.edgeCut S).ncard = 4 * S.ncard := by
  rw [← degree_sum G S hS]
  calc
    _ = ∑ _z ∈ (Set.toFinite S).toFinset, (4 : ℕ) :=
      Finset.sum_congr rfl fun z hz => hG.2.1 z (hS ((Set.toFinite S).mem_toFinset.mp hz))
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card S, Nat.mul_comm]

theorem vertex_deletion (G : Graph V E) (_hG : IsPrimitiveCompletion G) (v : G.vertexSet) :
    (G.deleteVerts {v.val}).vertexSet.ncard = G.vertexSet.ncard - 1 := by
  rw [Graph.vertexSet_deleteVerts, Set.ncard_sdiff_singleton_of_mem v.property]

theorem edge_deletion (G : Graph V E) (hG : IsPrimitiveCompletion G) (v : G.vertexSet) :
    (G.deleteVerts {v.val}).edgeSet.ncard = 2 * (G.vertexSet.ncard - 2) := by
  have hsub : {v.val} ⊆ V(G) := Set.singleton_subset_iff.mpr v.property
  have hshore : IsShore G {v.val} := by
    refine ⟨Set.singleton_nonempty _, hsub, fun h => ?_⟩
    have h1 := Set.ncard_mono h
    rw [Set.ncard_singleton] at h1
    exact (by omega : ¬ (3 : ℕ) ≤ 1) (hG.1.trans h1)
  have hlow := (hG.2.2 _ hshore).1
  have hsingle := degree_cut G hG _ hsub
  rw [Set.ncard_singleton] at hsingle
  have hrest := degree_cut G hG (V(G) \ {v.val}) Set.sdiff_subset
  rw [Graph.edgeCut_vertexSet_diff, Set.ncard_sdiff_singleton_of_mem v.property] at hrest
  unfold Graph.deleteVerts
  omega

theorem sparse_deletion (G : Graph V E) (hG : IsPrimitiveCompletion G) (v : G.vertexSet)
    (S : Set V) (hs : S.Nonempty) (hS : S ⊆ (G.deleteVerts {v.val}).vertexSet) :
    ((G.deleteVerts {v.val}).induce S).edgeSet.ncard ≤ 2 * (S.ncard - 1) := by
  rw [Graph.vertexSet_deleteVerts] at hS
  have hshore : IsShore G S := ⟨hs, hS.trans Set.sdiff_subset,
    fun h => (hS (h v.property)).2 rfl⟩
  have hlow := (hG.2.2 _ hshore).1
  have hdeg := degree_cut G hG S hshore.2.1
  have hsub : E((G.deleteVerts {v.val}).induce S) ⊆ E(G.induce S) := by
    rintro e ⟨x, y, hxy, hx, hy⟩
    exact ⟨x, y, (G.deleteVerts_isLink _ |>.mp hxy).1, hx, hy⟩
  exact (Set.ncard_mono hsub).trans (by omega)

end Martin
