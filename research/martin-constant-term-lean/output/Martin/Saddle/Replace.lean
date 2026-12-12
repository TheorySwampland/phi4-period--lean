import Martin.Tuple

/-!
# Replacing a labelled edge by a parallel copy

Keep the label `b` but give it the endpoints of `a`. If both labels already
belonged to the graph, the actual edge set and vertex set do not change.
-/

noncomputable section
open scoped Classical Graph

namespace Martin.Saddle

variable {V E : Type*} (H : Graph V E) (a b : E)

/-- The graph obtained by changing just the endpoints of the edge labelled `b`. -/
def replace : Graph V E where
  vertexSet := H.vertexSet
  IsLink e x y := H.IsLink (if e = b then a else e) x y
  isLink_symm := fun {_} _ => ⟨fun _ _ h => Graph.IsLink.symm h⟩
  eq_or_eq_of_isLink_of_isLink := fun {_ _ _ _ _} h h' => Graph.IsLink.left_eq_or_eq h h'
  left_mem_of_isLink := fun {_ _ _} h => Graph.IsLink.left_mem h

@[simp] theorem replace_vertexSet : (replace H a b).vertexSet = H.vertexSet := rfl

theorem replace_isLink (e : E) (x y : V) :
    (replace H a b).IsLink e x y ↔ H.IsLink (if e = b then a else e) x y := Iff.rfl

theorem mem_replace_iff (e : E) :
    e ∈ (replace H a b).edgeSet ↔ (if e = b then a else e) ∈ H.edgeSet :=
  (H.edge_mem_iff_exists_isLink _).symm

theorem replace_edgeSet (ha : a ∈ H.edgeSet) (hb : b ∈ H.edgeSet) :
    (replace H a b).edgeSet = H.edgeSet := by
  ext e
  rw [mem_replace_iff]
  by_cases h : e = b
  · simp [h, ha, hb]
  · rw [ite_eq_right h]

theorem mem_replace_induce_iff (S : Set V) (e : E) :
    e ∈ ((replace H a b).induce S).edgeSet ↔
      (if e = b then a else e) ∈ (H.induce S).edgeSet := Iff.rfl

end Martin.Saddle
