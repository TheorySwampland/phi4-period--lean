import Martin.Projection
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Fintype.Perm

/-!
# Ordering a tree partition

Use the actual finset of blocks in Atlas #25. A numbering of the blocks gives
a tree in each slot and assigns each edge to exactly one slot. Conversely the
slots of such an assignment are distinct when every spanning tree has an edge.
This gives the factorial for *ordering trees*, independently of the labelling
of copies of a single edge.
-/

noncomputable section

open ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Classical Graph

namespace Martin

variable {V E : Type*} [Finite V]

/-- An unordered partition with exactly the four clauses in `martinTerm`. -/
abbrev TreePartition (G : Graph V E) (n : ℕ) :=
  {P : Finset (Finset E) // P.card = n ∧ (∀ T ∈ P, IsSpanningTree G T) ∧
    (↑P : Set (Finset E)).PairwiseDisjoint id ∧ (P.biUnion id : Set E) = G.edgeSet}

/-- An ordered tree cover in which every actual edge is used exactly once. -/
abbrev TreeAssignment (G : Graph V E) (n : ℕ) :=
  {T : Fin n → Tree G // ∀ e ∈ G.edgeSet, ∃! i, e ∈ (T i).val}

namespace TreePartition

variable {G : Graph V E} {n : ℕ}

/-- Read a numbered partition in order. -/
def readOrder (x : Σ P : TreePartition G n, Fin n ≃ P.val) : TreeAssignment G n := by
  obtain ⟨P, f⟩ := x
  refine ⟨fun i => ⟨(f i).val, P.property.2.1 _ (f i).property⟩, ?_⟩
  intro e he
  rw [← P.property.2.2.2, Finset.mem_coe, Finset.mem_biUnion] at he
  obtain ⟨U, hU, heU⟩ := he
  obtain ⟨i, hi⟩ := f.surjective ⟨U, hU⟩
  have hi' : e ∈ (f i).val := by rw [hi]; exact heU
  refine ⟨i, hi', fun j hj => ?_⟩
  exact f.injective (Subtype.ext
    (P.property.2.2.1.elim_finset (f j).property (f i).property e hj hi'))

private def blocks (T : TreeAssignment G n) : Finset (Finset E) :=
  Finset.univ.image fun i => (T.val i).val

private theorem blocks_readOrder (P : TreePartition G n) (f : Fin n ≃ P.val) :
    blocks (readOrder ⟨P, f⟩) = P.val := by
  apply Finset.ext
  intro U
  rw [blocks, Finset.mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact (f i).property
  · intro hU
    obtain ⟨i, hi⟩ := f.surjective ⟨U, hU⟩
    exact ⟨i, Finset.mem_univ i, congrArg Subtype.val hi⟩

private theorem readOrder_injective : Function.Injective (readOrder (G := G) (n := n)) := by
  rintro ⟨P, f⟩ ⟨Q, g⟩ h
  have hPQ : P = Q := by
    apply Subtype.ext
    rw [← blocks_readOrder P f, ← blocks_readOrder Q g, h]
  subst Q
  have hfg : f = g := by
    apply Equiv.ext
    intro i
    exact Subtype.ext (congrArg (fun T : TreeAssignment G n => (T.val i).val) h)
  rw [hfg]

private theorem readOrder_surjective (hV : 2 ≤ G.vertexSet.ncard) :
    Function.Surjective (readOrder (G := G) (n := n)) := by
  intro T
  let b (i : Fin n) : Finset E := (T.val i).val
  have unique {e : E} {i j : Fin n} (hi : e ∈ b i) (hj : e ∈ b j) : i = j :=
    (T.property e ((T.val i).property.1 hi)).unique hi hj
  have hinj : Function.Injective b := by
    intro i j hij
    have hcard : (b i).card + 1 = G.vertexSet.ncard := (T.val i).property.2.1
    obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (b i).card by omega)
    exact unique he (hij ▸ he)
  have hcard : (blocks T).card = n := by
    rw [blocks, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have htree : ∀ U ∈ blocks T, IsSpanningTree G U := by
    intro U hU
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU
    exact (T.val i).property
  have hdisj : (↑(blocks T) : Set (Finset E)).PairwiseDisjoint id := by
    intro U hU W hW hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hW
    exact Finset.disjoint_left.mpr fun _ he he' => hne (congrArg b (unique he he'))
  have hcover : ((blocks T).biUnion id : Set E) = G.edgeSet := by
    ext e
    rw [Finset.mem_coe, Finset.mem_biUnion]
    constructor
    · rintro ⟨U, hU, he⟩
      exact (htree U hU).1 he
    · intro he
      obtain ⟨i, hi, _⟩ := T.property e he
      exact ⟨b i, Finset.mem_image_of_mem b (Finset.mem_univ i), hi⟩
  let P : TreePartition G n := ⟨blocks T, hcard, htree, hdisj, hcover⟩
  let f : Fin n → P.val := fun i => ⟨b i, Finset.mem_image_of_mem b (Finset.mem_univ i)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => hinj (congrArg (fun u : P.val => u.val) h), ?_⟩
    rintro ⟨U, hU⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hU
    exact ⟨i, Subtype.ext hi⟩
  exact ⟨⟨P, Equiv.ofBijective f hf⟩, Subtype.ext (funext fun _ => Subtype.ext rfl)⟩

/-- Numbering the blocks is equivalent to assigning edges to ordered tree slots.
The lower bound on vertices excludes repeated empty trees. -/
def orderEquiv (G : Graph V E) (hV : 2 ≤ G.vertexSet.ncard) (n : ℕ) :
    (Σ P : TreePartition G n, Fin n ≃ P.val) ≃ TreeAssignment G n :=
  Equiv.ofBijective readOrder ⟨readOrder_injective, readOrder_surjective hV⟩

theorem card_assignment (G : Graph V E) (hV : 2 ≤ G.vertexSet.ncard) (n : ℕ) :
    Nat.card (TreeAssignment G n) = n.factorial * Nat.card (TreePartition G n) := by
  let e : (Σ P : TreePartition G n, Fin n ≃ P.val) ≃ TreePartition G n × Equiv.Perm (Fin n) :=
    Equiv.sigmaEquivProdOfEquiv fun P =>
      Equiv.equivCongr (Equiv.refl (Fin n)) (Finset.equivFinOfCardEq P.property.1)
  have hperm : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [Nat.card_congr ((orderEquiv G hV n).symm.trans e), Nat.card_prod, hperm, Nat.mul_comm]

end TreePartition

/-- Ordering the unordered partition in Atlas #25 contributes exactly `(2r)!`.
The result also covers the zero-copy convention. -/
theorem orderedCount_eq_martinTerm [Finite E] (H : Graph V E) (hV : 2 ≤ H.vertexSet.ncard)
    (r : ℕ) : orderedCount H r = (2 * r).factorial * martinTerm H r := by
  let e : {T : Fin (2 * r) → Tree (parallelCopies H r) // Ordered (H := H) T} ≃
      TreeAssignment (parallelCopies H r) (2 * r) :=
    Equiv.subtypeEquivRight fun _ =>
      ⟨fun h ⟨a, j⟩ ha => h a ((mem_parallel_iff H r (a, j)).mp ha) j,
       fun h a ha j => h (a, j) ((mem_parallel_iff H r (a, j)).mpr ha)⟩
  refine (Nat.card_congr e).trans ?_
  rw [TreePartition.card_assignment (parallelCopies H r) hV (2 * r)]
  -- Forget the choice of decidable equality used by the two finite unions.
  simp only [martinTerm, TreePartition, Set.ncard_ofPred, Finset.coe_biUnion]

end Martin
