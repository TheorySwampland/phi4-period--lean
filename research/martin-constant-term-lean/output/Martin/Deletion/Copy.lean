import Martin.Count

/-! Deletion and copying commute with the original labels. -/

open ResearchAtlas.Atlas0025MartinSequenceCompleteness

namespace Martin.Deletion

variable {V E : Type*}

theorem parallel_delete (G : Graph V E) (S : Set V) (r : ℕ) :
    parallelCopies (G.deleteVerts S) r = (parallelCopies G r).deleteVerts S :=
  Graph.ext rfl (fun _ _ _ => Iff.rfl)

theorem incidence_copies (G : Graph V E) (v : V) (r : ℕ) :
    ((parallelCopies G r).incidenceSet v).ncard = (G.incidenceSet v).ncard * r := by
  rw [show (parallelCopies G r).incidenceSet v =
        G.incidenceSet v ×ˢ (Set.univ : Set (Fin r)) from
      Set.ext fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩,
    Set.ncard_prod, Set.ncard_univ, Nat.card_fin]

theorem loop_copies (G : Graph V E) (v : V) (r : ℕ) :
    ((parallelCopies G r).loopSet v).ncard = (G.loopSet v).ncard * r := by
  rw [show (parallelCopies G r).loopSet v =
        G.loopSet v ×ˢ (Set.univ : Set (Fin r)) from
      Set.ext fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩,
    Set.ncard_prod, Set.ncard_univ, Nat.card_fin]

theorem regular_copies (G : Graph V E) (k r : ℕ)
    (hG : ∀ u ∈ G.vertexSet, (G.incidenceSet u).ncard + (G.loopSet u).ncard = 2 * k) :
    ∀ u ∈ (parallelCopies G r).vertexSet,
      ((parallelCopies G r).incidenceSet u).ncard + ((parallelCopies G r).loopSet u).ncard =
        2 * (k * r) := by
  intro u hu
  rw [incidence_copies, loop_copies, ← Nat.add_mul, hG _ hu, Nat.mul_assoc]

/-- The actual count is the cardinality of the unordered partition of the
copied completion after deleting the same vertex. -/
theorem martin_as_partition [Finite V] [Finite E] (G : Graph V E) (v : V) (r : ℕ) :
    martinTerm (G.deleteVerts {v}) r =
      Nat.card (TreePartition ((parallelCopies G r).deleteVerts {v}) (2 * r)) := by
  rw [← parallel_delete]
  simp only [martinTerm, TreePartition, Set.ncard_ofPred, Finset.coe_biUnion]

end Martin.Deletion
