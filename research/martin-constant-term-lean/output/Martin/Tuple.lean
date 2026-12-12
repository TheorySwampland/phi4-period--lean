import ResearchAtlas.Atlas0025MartinSequenceCompleteness.Definition

/-!
An ordered partition of labelled edges forgets to a balanced tuple of trees.
An occurrence of an edge remembers the slot in that tuple, including repeated trees.
-/
noncomputable section

open ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Classical Graph

namespace Martin

variable {V E : Type*} [Finite V]

/-- A spanning tree in the precise cut convention of Atlas #25. -/
abbrev Tree (H : Graph V E) := {T : Finset E // IsSpanningTree H T}

/-- Slots of an ordered tree tuple in which the given edge occurs. -/
abbrev Occ {H : Graph V E} {n : ℕ} (T : Fin n → Tree H) (e : E) :=
  {i : Fin n // e ∈ (T i).val}

/-- Each actual edge occurs in exactly half the trees. -/
def Balanced {H : Graph V E} {r : ℕ} (T : Fin (2 * r) → Tree H) : Prop :=
  ∀ e ∈ H.edgeSet, Nat.card (Occ T e) = r

/-- The number of ordered balanced tuples, allowing repetitions. -/
def tupleCount (H : Graph V E) (r : ℕ) : ℕ :=
  Nat.card {T : Fin (2 * r) → Tree H // Balanced T}

/-- Assign all labelled copies to slots, with a spanning tree in each slot. -/
def Ordered {H : Graph V E} {r : ℕ}
    (T : Fin (2 * r) → Tree (parallelCopies H r)) : Prop :=
  ∀ e ∈ H.edgeSet, ∀ j : Fin r, ∃! i, (e, j) ∈ (T i).val

/-- The ordered counterpart of the Atlas Martin term. -/
def orderedCount (H : Graph V E) (r : ℕ) : ℕ :=
  Nat.card {T : Fin (2 * r) → Tree (parallelCopies H r) // Ordered (H := H) T}

end Martin
