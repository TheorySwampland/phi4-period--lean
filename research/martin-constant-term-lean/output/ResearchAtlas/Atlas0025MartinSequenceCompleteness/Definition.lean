module

public import Mathlib.Combinatorics.Graph.Connected.EdgeCut
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Primitive φ⁴ periods and Martin sequences

The graph, projective chart and normalization follow
[Panzer–Yeats](https://arxiv.org/html/2304.05299v2), Definition 1.1, Theorem 1.3,
Definition 1.7 and Conjecture 1.10.
-/

@[expose] public section
namespace ResearchAtlas.Atlas0025MartinSequenceCompleteness

open MeasureTheory
open scoped Graph BigOperators

variable {V E : Type*}

/-- A proper vertex bipartition has two nonempty shores inside the graph. -/
def IsShore (G : Graph V E) (S : Set V) : Prop :=
  S.Nonempty ∧ S ⊂ V(G)

/-- A 4-regular graph with at least three vertices whose proper cuts have size
at least four and whose four-edge cuts isolate one vertex. Each loop counts
twice in the degree. The cut lower bound also enforces connectedness. -/
def IsPrimitiveCompletion [Finite V] [Finite E] (G : Graph V E) : Prop :=
  3 ≤ V(G).ncard ∧
    (∀ v ∈ V(G), (G.incidenceSet v).ncard + (G.loopSet v).ncard = 4) ∧
    ∀ S, IsShore G S →
      4 ≤ (G.edgeCut S).ncard ∧
      ((G.edgeCut S).ncard = 4 → S.ncard = 1 ∨ (V(G) \ S).ncard = 1)

/-- An edge set spanning a connected subgraph with |V| − 1 edges.
Meeting every proper cut is the finite connectedness criterion. -/
def IsSpanningTree [Finite V] (G : Graph V E) (T : Finset E) : Prop :=
  (T : Set E) ⊆ E(G) ∧ T.card + 1 = V(G).ncard ∧
    ∀ S, IsShore G S → ∃ e ∈ T, e ∈ G.edgeCut S

open scoped Classical in
/-- The first Symanzik polynomial evaluated at real edge parameters, with the
monomial for a spanning tree given by the product over its complementary edges. -/
noncomputable def symanzik [Finite V] [Fintype E] (H : Graph V E) (x : E → ℝ) : ℝ :=
  let edges := H.edgeSet.toFinset
  ∑ T ∈ edges.powerset.filter (IsSpanningTree H), ∏ e ∈ edges \ T, x e

open scoped Classical in
/-- The period with the chosen edge parameter fixed to one. The other
parameters range independently over the positive reals with product Lebesgue
measure. On primitive decompletions the integral converges. -/
noncomputable def period [Finite V] [Fintype E] (H : Graph V E) (e₀ : H.edgeSet) : ℝ :=
  let Free := {e : E // e ∈ H.edgeSet ∧ e ≠ e₀.val}
  letI : Fintype Free := Fintype.ofFinite Free
  ∫ x : Free → ℝ in {x | ∀ i, 0 < x i},
    ((symanzik H fun e => if h : e ∈ H.edgeSet ∧ e ≠ e₀.val then x ⟨e, h⟩ else 1) ^ 2)⁻¹

/-- Each original edge acquires r distinctly labelled copies with its original ends. -/
def parallelCopies (G : Graph V E) (r : ℕ) : Graph V (E × Fin r) where
  vertexSet := G.vertexSet
  IsLink e x y := G.IsLink e.1 x y
  isLink_symm := fun {_} _ => ⟨fun _ _ h => Graph.IsLink.symm h⟩
  eq_or_eq_of_isLink_of_isLink := fun {_ _ _ _ _} h h' => Graph.IsLink.left_eq_or_eq h h'
  left_mem_of_isLink := fun {_ _ _} h => Graph.IsLink.left_mem h

open scoped Classical in
/-- The Martin invariant of a 4r-regular completion, computed on its
decompletion H by Panzer–Yeats, Theorem 1.3. A partition is an unordered
family of 2r pairwise disjoint spanning trees covering every labelled edge. -/
noncomputable def martinTerm [Finite V] [Finite E] (decompletion : Graph V E) (r : ℕ) : ℕ :=
  let H := parallelCopies decompletion r
  Set.ncard {P : Finset (Finset (E × Fin r)) |
    P.card = 2 * r ∧ (∀ T ∈ P, IsSpanningTree H T) ∧
    (↑P : Set (Finset (E × Fin r))).PairwiseDisjoint id ∧
    (P.biUnion id : Set (E × Fin r)) = H.edgeSet}

end ResearchAtlas.Atlas0025MartinSequenceCompleteness
