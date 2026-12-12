import Martin.Order
import Martin.Degree

/-!
# Vanishing in the presence of a loop

No tree in a partition can contain a loop. If a loop is deleted along with its
vertex, restricted handshaking on the two shores shows that the remaining edge
count is too large. The additive form of the tree size identity works even when
the deletion leaves no vertices.
-/

open ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Classical Graph

namespace Martin.Deletion

variable {V E : Type*} [Finite V]

/-- An ordered assignment covers the actual edge set exactly once. -/
theorem assignment_edge_count (H : Graph V E) (k : ℕ) (T : TreeAssignment H k) :
    H.edgeSet.ncard + k = k * H.vertexSet.ncard := by
  let b (i : Fin k) := (T.val i).val
  have hcov : H.edgeSet = (Finset.univ.biUnion b : Set E) := by
    ext e
    rw [Finset.mem_coe, Finset.mem_biUnion]
    constructor
    · intro he
      obtain ⟨i, hi, _⟩ := T.property e he
      exact ⟨i, Finset.mem_univ _, hi⟩
    · rintro ⟨i, _, hi⟩
      exact (T.val i).property.1 hi
  have hd : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint b := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun e he he' =>
      hij ((T.property e ((T.val i).property.1 he)).unique he he')
  have hcard (i : Fin k) : (b i).card + 1 = H.vertexSet.ncard := (T.val i).property.2.1
  rw [hcov, Set.ncard_coe_finset, Finset.card_biUnion hd]
  calc
    _ = ∑ i : Fin k, ((b i).card + 1) := by simp [Finset.sum_add_distrib]
    _ = _ := by simp [hcard]

/-- Deleting a loop cannot destroy a cut witness, so minimal tree size
excludes it. This uses the Atlas cut definition directly. -/
theorem assignment_loopless (H : Graph V E) (k : ℕ) (T : TreeAssignment H k) :
    ∀ e x, ¬ H.IsLink e x x := by
  intro e x hl
  obtain ⟨i, hi, _⟩ := T.property e hl.edge_mem
  have hcut : ∀ S, IsShore H S → ∃ f ∈ (T.val i).val.erase e, f ∈ H.edgeCut S := by
    intro S hS
    obtain ⟨f, hf, hcross⟩ := (T.val i).property.2.2 S hS
    refine ⟨f, Finset.mem_erase.mpr ⟨?_, hf⟩, hcross⟩
    rintro rfl
    rcases hl.mem_edgeCut_iff.mp hcross with h | h <;> exact h.2 h.1
  have hle := vertex_ncard_le_of_hits_cuts H _ hcut
  rw [Finset.card_erase_add_one hi, ← (T.val i).property.2.1] at hle
  exact Nat.not_succ_le_self _ hle

variable [Finite E]

private theorem regular_cut (G : Graph V E) (k : ℕ)
    (hG : ∀ u ∈ G.vertexSet, (G.incidenceSet u).ncard + (G.loopSet u).ncard = 2 * k)
    (S : Set V) (hS : S ⊆ G.vertexSet) :
    2 * (G.induce S).edgeSet.ncard + (G.edgeCut S).ncard = 2 * (k * S.ncard) := by
  rw [← degree_sum G S hS]
  calc
    _ = ∑ _u ∈ (Set.toFinite S).toFinset, 2 * k :=
      Finset.sum_congr rfl fun u hu => hG u (hS ((Set.toFinite S).mem_toFinset.mp hu))
    _ = _ := by
      rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card S,
        Nat.mul_comm S.ncard, Nat.mul_assoc]

/-- In any finite 2k-regular multigraph with a loop the ordered count vanishes
for every deletion vertex, including the vertex of the loop. -/
theorem assignment_zero_of_loop (G : Graph V E) (k : ℕ)
    (hG : ∀ u ∈ G.vertexSet, (G.incidenceSet u).ncard + (G.loopSet u).ncard = 2 * k)
    (v : G.vertexSet) (hl : ∃ e x, G.IsLink e x x) :
    Nat.card (TreeAssignment (G.deleteVerts {v.val}) k) = 0 := by
  obtain ⟨e, x, hx⟩ := hl
  refine Nat.card_eq_zero.mpr (.inl ⟨fun T => ?_⟩)
  by_cases hv : x = v.val
  · subst x
    have hsingle := regular_cut G k hG {v.val} (Set.singleton_subset_iff.mpr v.property)
    have hrest := regular_cut G k hG (V(G) \ {v.val}) Set.sdiff_subset
    rw [Set.ncard_singleton, Nat.mul_one] at hsingle
    rw [Graph.edgeCut_vertexSet_diff] at hrest
    have hpos : 0 < (G.induce {v.val}).edgeSet.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, v.val, v.val, hx, rfl, rfl⟩
    have hsize := assignment_edge_count _ k T
    rw [Graph.vertexSet_deleteVerts] at hsize
    unfold Graph.deleteVerts at hsize
    omega
  · exact assignment_loopless _ k T e x ((G.deleteVerts_isLink _).mpr ⟨hx, hv, hv⟩)

end Martin.Deletion
