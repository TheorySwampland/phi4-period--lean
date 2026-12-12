import Martin.Deletion.Basic

/-!
# A common orientation space for two decompletions

Use all labelled edges surviving the respective deletions. A choice on
the intersection orders its two endpoints. The left colouring uses the
first endpoint as its initial vertex and the right uses the second.
-/

noncomputable section
open scoped Classical Graph

namespace Martin.Deletion

variable {V E : Type*} (G : Graph V E) (v w : V)

/-- The actual vertices different from both roots. -/
abbrev Interior := {u : V // u ∈ G.vertexSet ∧ u ≠ v ∧ u ≠ w}

/-- Edges common to both deletions, with their labels retained. -/
abbrev Shared := {e : E // e ∈ (G.deleteVerts {v}).edgeSet ∧ e ∈ (G.deleteVerts {w}).edgeSet}

def leftEdge (e : Shared G v w) : (G.deleteVerts {v}).edgeSet := ⟨e.val, e.property.1⟩

def rightEdge (e : Shared G v w) : (G.deleteVerts {w}).edgeSet := ⟨e.val, e.property.2⟩

/-- All orientations on the shared edges. -/
abbrev Choice := (e : Shared G v w) →
  {z : Interior G v w × Interior G v w // G.IsLink e.val z.1.val z.2.val}

end Martin.Deletion
