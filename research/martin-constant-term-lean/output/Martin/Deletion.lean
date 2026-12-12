import Martin.Deletion.Compare
import Martin.Deletion.Copy
import Martin.Deletion.Loop
import Martin.Coefficient

/-!
# Independence of the deleted vertex

This proves the deletion-invariance assertion in Panzer–Yeats, Theorem 1.3,
directly for tree partitions. It uses orientation reversal and finite
inclusion-exclusion, with no input about the recursive invariant.
-/

open ResearchAtlas.Atlas0025MartinSequenceCompleteness

namespace Martin

variable {V E : Type*} [Finite V] [Finite E]

/-- Ordering the colours: the regular graph may have loops or parallel edges. -/
theorem tree_assignment_deletion_eq (G : Graph V E) (k : ℕ)
    (hG : ∀ u ∈ G.vertexSet, (G.incidenceSet u).ncard + (G.loopSet u).ncard = 2 * k)
    (v w : G.vertexSet) :
    Nat.card (TreeAssignment (G.deleteVerts {v.val}) k) =
    Nat.card (TreeAssignment (G.deleteVerts {w.val}) k) := by
  by_cases h : ∃ e x, G.IsLink e x x
  · rw [Deletion.assignment_zero_of_loop G k hG v h, Deletion.assignment_zero_of_loop G k hG w h]
  push Not at h
  apply Deletion.assignment_eq_of_interior_degree G k v w h
  intro x hx _ _
  have hempty : G.loopSet x = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e => h e x
  simpa only [hempty, Set.ncard_empty, Nat.add_zero] using hG x hx

/-- The unordered partition count does not depend on the vertex deleted
from a finite 2k-regular multigraph with at least three vertices. -/
theorem tree_partition_deletion_eq (G : Graph V E) (k : ℕ)
    (hn : 3 ≤ G.vertexSet.ncard)
    (hG : ∀ u ∈ G.vertexSet, (G.incidenceSet u).ncard + (G.loopSet u).ncard = 2 * k)
    (v w : G.vertexSet) :
    Nat.card (TreePartition (G.deleteVerts {v.val}) k) =
    Nat.card (TreePartition (G.deleteVerts {w.val}) k) := by
  have hv (u : G.vertexSet) : 2 ≤ (G.deleteVerts {u.val}).vertexSet.ncard := by
    rw [Graph.vertexSet_deleteVerts, Set.ncard_sdiff_singleton_of_mem u.property]
    omega
  have h := tree_assignment_deletion_eq G k hG v w
  rw [TreePartition.card_assignment _ (hv v), TreePartition.card_assignment _ (hv w)] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) h

/-- Unordered partitions of the actual labelled copies, for every replication
count. Four-regularity suffices, including disconnected graphs and loops. -/
theorem martin_deletion_eq (G : Graph V E) (hn : 3 ≤ G.vertexSet.ncard)
    (hG : ∀ u ∈ G.vertexSet, (G.incidenceSet u).ncard + (G.loopSet u).ncard = 4)
    (v w : G.vertexSet) :
    martinTerm (G.deleteVerts {v.val}) = martinTerm (G.deleteVerts {w.val}) := by
  funext r
  rw [Deletion.martin_as_partition, Deletion.martin_as_partition]
  exact tree_partition_deletion_eq (parallelCopies G r) (2 * r) hn
    (Deletion.regular_copies G 2 r hG) v w

/-- Both the deletion vertex and the fixed edge may change simultaneously. -/
theorem chart_deletion_eq (G : Graph V E) (hG : IsPrimitiveCompletion G)
    (v w : G.vertexSet) (e : (G.deleteVerts {v.val}).edgeSet) (d : (G.deleteVerts {w.val}).edgeSet) :
    moments (phiChart (G.deleteVerts {v.val}) e) = moments (phiChart (G.deleteVerts {w.val}) d) := by
  funext r
  have h := martin_chart_deletion G hG v e r
  rw [martin_deletion_eq G hG.1 hG.2.1 v w, martin_chart_deletion G hG w d r] at h
  exact (mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))) h).symm

end Martin
