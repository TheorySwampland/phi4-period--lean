import Martin.Tuple

/-!
# Projecting trees through the copy labels

A set meeting every proper cut of a finite vertex set needs at least one edge
per vertex after the first. Applying this bound to the image of a copied tree
forces the projection to be injective. This uses the Atlas cut criterion
directly, including when the graph has loops or parallel edges.
-/

open ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Classical Graph

namespace Martin

variable {V E : Type*}

theorem mem_parallel_iff (H : Graph V E) (r : ℕ) (e : E × Fin r) :
    e ∈ (parallelCopies H r).edgeSet ↔ e.1 ∈ H.edgeSet :=
  (H.edge_mem_iff_exists_isLink e.1).symm

variable [Finite V]

/-- Grow a shore one vertex at a time. Once both ends lie in the enlarged
shore the chosen edge cannot cross any further shore containing it. -/
private theorem grow_shore (H : Graph V E) (T : Finset E) (S : Set V)
    (hne : S.Nonempty) (hsub : S ⊆ V(H))
    (hcut : ∀ U, S ⊆ U → IsShore H U → ∃ e ∈ T, e ∈ H.edgeCut U) :
    V(H).ncard ≤ S.ncard + T.card := by
  induction T using Finset.eraseInduction generalizing S with
  | _ T ih =>
    rcases Set.eq_or_ssubset_of_subset hsub with rfl' | hs
    · rw [rfl']
      exact Nat.le_add_right _ _
    obtain ⟨e, he, x, y, hxy, hx, hy⟩ := hcut S Set.Subset.rfl ⟨hne, hs⟩
    have hrest : ∀ U, insert y S ⊆ U → IsShore H U →
        ∃ f ∈ T.erase e, f ∈ H.edgeCut U := by
      intro U hU hu
      have hSU : S ⊆ U := (Set.subset_insert y S).trans hU
      obtain ⟨f, hf, hfU⟩ := hcut U hSU hu
      refine ⟨f, Finset.mem_erase.mpr ⟨?_, hf⟩, hfU⟩
      rintro rfl
      rcases hxy.mem_edgeCut_iff.mp hfU with h | h
      · exact h.2 (hU (Set.mem_insert y S))
      · exact h.2 (hSU hx)
    have h := ih e he (insert y S) (Set.insert_nonempty _ _)
      (Set.insert_subset hxy.right_mem hsub) hrest
    rw [Set.ncard_insert_of_notMem hy, Nat.add_assoc, Nat.add_comm 1,
      Finset.card_erase_add_one he] at h
    exact h

/-- The cut criterion alone gives the lower bound, even without a
finiteness assumption on the ambient edge type. -/
theorem vertex_ncard_le_of_hits_cuts (H : Graph V E) (T : Finset E)
    (hcut : ∀ S, IsShore H S → ∃ e ∈ T, e ∈ H.edgeCut S) :
    V(H).ncard ≤ T.card + 1 := by
  rcases Set.eq_empty_or_nonempty V(H) with h | ⟨x, hx⟩
  · simp [h]
  simpa only [Set.ncard_singleton, Nat.add_comm 1] using
    grow_shore H T {x} (Set.singleton_nonempty x) (Set.singleton_subset_iff.mpr hx)
      (fun U _ => hcut U)

/-- A labelled set is a spanning tree exactly when it projects to one and
uses each original edge at most once. No positivity assumption on `r` is needed. -/
theorem spanning_parallel_iff (H : Graph V E) (r : ℕ) (T : Finset (E × Fin r)) :
    IsSpanningTree (parallelCopies H r) T ↔
      IsSpanningTree H (T.image Prod.fst) ∧ Set.InjOn Prod.fst (T : Set (E × Fin r)) := by
  constructor
  · rintro ⟨hsub, hcard, hcut⟩
    have hits : ∀ S, IsShore H S → ∃ e ∈ T.image Prod.fst, e ∈ H.edgeCut S := by
      intro S hs
      obtain ⟨e, he, h⟩ := hcut S hs
      exact ⟨e.1, Finset.mem_image_of_mem Prod.fst he, h⟩
    have hle := vertex_ncard_le_of_hits_cuts H _ hits
    change T.card + 1 = V(H).ncard at hcard
    have hsize : (T.image Prod.fst).card = T.card :=
      le_antisymm Finset.card_image_le (Nat.le_of_add_le_add_right (hcard.le.trans hle))
    refine ⟨⟨?_, by rw [hsize, hcard], hits⟩, Finset.card_image_iff.mp hsize⟩
    intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    exact (mem_parallel_iff H r f).mp (hsub hf)
  · rintro ⟨⟨hsub, hcard, hcut⟩, hinj⟩
    rw [Finset.card_image_iff.mpr hinj] at hcard
    refine ⟨?_, hcard, ?_⟩
    · intro e he
      exact (mem_parallel_iff H r e).mpr (hsub (Finset.mem_image_of_mem Prod.fst he))
    · intro S hs
      obtain ⟨e, he, h⟩ := hcut S hs
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
      exact ⟨f, hf, h⟩

end Martin
