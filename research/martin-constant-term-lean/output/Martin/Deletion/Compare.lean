import Martin.Deletion.Color
import Martin.Deletion.Incidence
import Martin.Deletion.Orientation
import Martin.Deletion.Reversal
import Martin.Deletion.Sum

/-!
# Changing the root by orientation reversal

Fix v and w. After deleting v, root the colours at w, and conversely.
Compare the counts at each orientation of the edges avoiding the two roots.
Only the degrees at the vertices other than v and w are needed here.
-/

noncomputable section
open scoped Classical

namespace Martin.Deletion

variable {V E : Type*} [Finite V] [Finite E]

theorem Side.count {U W Ω : Type*} [Finite U] [Finite W] [Fintype Ω]
    {H : Graph V E} {ρ : V} {x : U → V} {j : W → H.edgeSet}
    {S : Ω → H.edgeSet → U} {opp : Ω → W → U}
    (hs : Side H ρ x j S opp) (k : ℕ) :
    Nat.card (TreeAssignment H k) = ∑ d : Ω, ways (Fin k) (S d) j (opp d) := by
  rw [card_valid, ← hs.sum_ways]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun c =>
    valid_iff_unique H ρ x hs.root_mem hs.inj hs.cover hs.loopless c)

/-- The comparison needs regularity only away from the two designated roots. -/
theorem assignment_eq_of_interior_degree (G : Graph V E) (k : ℕ) (v w : G.vertexSet)
    (hl : ∀ e x, ¬ G.IsLink e x x)
    (hdeg : ∀ x ∈ G.vertexSet, x ≠ v.val → x ≠ w.val → (G.incidenceSet x).ncard = 2 * k) :
    Nat.card (TreeAssignment (G.deleteVerts {v.val}) k) =
      Nat.card (TreeAssignment (G.deleteVerts {w.val}) k) := by
  by_cases he : v.val = w.val
  · rw [he]
  let := Fintype.ofFinite (Choice G v.val w.val)
  obtain ⟨S, T, hs, ht⟩ := exists_sides G v.val w.val v.property w.property he hl
  rw [hs.count, ht.count]
  refine Finset.sum_congr rfl fun d _ =>
    ways_eq (Fin k) (S d) (T d) _ _ hs.embed ht.embed (fun u => ?_)
  rw [load_add_load G v.val w.val he S T hs ht d u, Nat.card_fin]
  exact hdeg u.val u.property.1 u.property.2.1 u.property.2.2

end Martin.Deletion
