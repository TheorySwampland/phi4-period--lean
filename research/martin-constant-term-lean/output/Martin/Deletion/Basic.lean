import Martin.Order

/-!
# The two roots and the colour slots

After choosing a root in a decompletion, each nonroot vertex has one outgoing
edge in every tree colour. In comparing two deletions the remaining vertices
are the same. The internal edges admit a choice of orientation, while edges
incident to the root have only one possible nonroot end.

The auxiliary coloured sets below record constraints on the internal edges.
A balanced constraint uses the same set of vertex-colour slots at both ends.
-/

noncomputable section
open ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Classical

namespace Martin.Deletion

variable {V E A B U W I Ω : Type*}

/-- The edges of the indicated colour, in the ambient edge type. -/
def block [Finite E] (H : Graph V E) (c : H.edgeSet → I) (i : I) : Finset E :=
  (Set.toFinite {e : E | ∃ he : e ∈ H.edgeSet, c ⟨e, he⟩ = i}).toFinset

theorem mem_block [Finite E] (H : Graph V E) (c : H.edgeSet → I) (i : I) (e : E) :
    e ∈ block H c i ↔ ∃ he : e ∈ H.edgeSet, c ⟨e, he⟩ = i :=
  Set.Finite.mem_toFinset _

def Valid [Finite V] [Finite E] (H : Graph V E) (c : H.edgeSet → I) : Prop :=
  ∀ i, IsSpanningTree H (block H c i)

/-- The initial vertex of each edge is one of its nonroot ends. -/
def Start (H : Graph V E) (x : U → V) (s : H.edgeSet → U) : Prop :=
  ∀ e, H.Inc e.val (x (s e))

/-- Every vertex-colour slot is filled exactly once. -/
def Slots (s : A → U) (c : A → I) : Prop :=
  Function.Bijective (fun e => (s e, c e))

/-- The same vertex-colour slots occur at the two ends. -/
def EqualEnds (f g : W → U) (F : Set (W × I)) : Prop :=
  (fun z => (f z.1, z.2)) '' F = (fun z => (g z.1, z.2)) '' F

def Forces (j : W → A) (c : A → I) (F : Set (W × I)) : Prop :=
  ∀ z ∈ F, c (j z.1) = z.2

/-- No nonempty balanced set is present in this colouring. -/
def Acyclic (j : W → A) (f g : W → U) (c : A → I) : Prop :=
  ∀ F : Set (W × I), EqualEnds f g F → Forces j c F → F = ∅

/-- Number of colourings of a fixed orientation with no cycles. -/
def ways (I : Type*) (s : A → U) (j : W → A) (g : W → U) : ℕ :=
  Nat.card {c : A → I // Slots s c ∧ Acyclic j (s ∘ j) g c}

/-- Number of incident edges assigned to a vertex. -/
def load (s : A → U) (u : U) : ℕ := Nat.card {a : A // s a = u}

/-- One side of the comparison. Ω parametrizes all choices of initial ends
bijectively. Only internal edges have an alternative end in U. -/
structure Side (H : Graph V E) (ρ : V) (x : U → V) (j : W → H.edgeSet)
    (S : Ω → H.edgeSet → U) (opp : Ω → W → U) : Prop where
  root_mem : ρ ∈ H.vertexSet
  inj : Function.Injective x
  cover : Set.range x = H.vertexSet \ {ρ}
  loopless : ∀ e v, ¬ H.IsLink e v v
  embed : Function.Injective j
  distinct : ∀ d w, S d (j w) ≠ opp d w
  ends : ∀ d e u, H.Inc e.val (x u) ↔ u = S d e ∨ ∃ w, j w = e ∧ u = opp d w
  complete : ∀ s, Start H x s → ∃! d, S d = s

end Martin.Deletion
