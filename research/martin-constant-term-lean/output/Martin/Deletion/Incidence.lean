import Martin.Deletion.Pair
import Mathlib.Data.Sum.Basic

/-!
# Complementary loads at an interior vertex

For a fixed choice of directions, the two sets of outgoing edges at a given
interior vertex form a disjoint partition of its original incident edges. An
edge to either root survives one deletion. A shared edge occurs at the selected
vertex on just one side because the two sides select opposite ends.
-/

namespace Martin.Deletion

theorem load_add_load {V E : Type*} [Finite V] [Finite E]
    (G : Graph V E) (v w : V) (hne : v ≠ w)
    (S : Choice G v w → (G.deleteVerts {v}).edgeSet → Interior G v w)
    (T : Choice G v w → (G.deleteVerts {w}).edgeSet → Interior G v w)
    (hs : Side (G.deleteVerts {v}) w Subtype.val (leftEdge G v w) S
      (fun d => T d ∘ rightEdge G v w))
    (ht : Side (G.deleteVerts {w}) v Subtype.val (rightEdge G v w) T
      (fun d => S d ∘ leftEdge G v w))
    (d : Choice G v w) (u : Interior G v w) :
    load (S d) u + load (T d) u = (G.incidenceSet u.val).ncard := by
  let L := {a : (G.deleteVerts {v}).edgeSet // S d a = u}
  let R := {b : (G.deleteVerts {w}).edgeSet // T d b = u}
  let f : L → G.incidenceSet u.val := fun a =>
    ⟨a.val.val, Graph.Inc.mono Graph.deleteVerts_le
      ((hs.ends d a.val u).mpr (.inl a.property.symm))⟩
  let g : R → G.incidenceSet u.val := fun b =>
    ⟨b.val.val, Graph.Inc.mono Graph.deleteVerts_le
      ((ht.ends d b.val u).mpr (.inl b.property.symm))⟩
  unfold load
  rw [← Nat.card_sum, ← Nat.card_coe_set_eq]
  refine Nat.card_eq_of_bijective (Sum.elim f g) ⟨Sum.elim_injective.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a b h
    have he : a.val.val = b.val.val := congrArg (fun e : G.incidenceSet u.val => e.val) h
    exact Subtype.ext (Subtype.ext he)
  · intro a b h
    have he : a.val.val = b.val.val := congrArg (fun e : G.incidenceSet u.val => e.val) h
    exact Subtype.ext (Subtype.ext he)
  · intro a b hab
    have he : a.val.val = b.val.val := congrArg Subtype.val hab
    let e : Shared G v w := ⟨a.val.val, a.val.property, he.symm ▸ b.val.property⟩
    have hr : rightEdge G v w e = b.val := Subtype.ext he
    apply hs.distinct d e
    change S d a.val = T d (rightEdge G v w e)
    rw [hr, a.property, b.property]
  · intro e
    obtain ⟨x, hx⟩ : G.Inc e.val u.val := e.property
    have hsurv : (G.deleteVerts {v}).Inc e.val u.val ∨
        (G.deleteVerts {w}).Inc e.val u.val := by
      by_cases hv : x = v
      · subst x
        exact .inr ⟨v, (G.deleteVerts_isLink _).mpr ⟨hx, u.property.2.2, hne⟩⟩
      · exact .inl ⟨x, (G.deleteVerts_isLink _).mpr ⟨hx, u.property.2.1, hv⟩⟩
    rcases hsurv with hl | hr
    · let a : (G.deleteVerts {v}).edgeSet := ⟨e.val, hl.edge_mem⟩
      rcases (hs.ends d a u).mp hl with ha | ⟨j, hj, hj'⟩
      · exact ⟨.inl ⟨a, ha.symm⟩, rfl⟩
      · have he : j.val = e.val := congrArg Subtype.val hj
        exact ⟨.inr ⟨rightEdge G v w j, hj'.symm⟩, Subtype.ext he⟩
    · let b : (G.deleteVerts {w}).edgeSet := ⟨e.val, hr.edge_mem⟩
      rcases (ht.ends d b u).mp hr with hb | ⟨j, hj, hj'⟩
      · exact ⟨.inr ⟨b, hb.symm⟩, rfl⟩
      · have he : j.val = e.val := congrArg Subtype.val hj
        exact ⟨.inl ⟨leftEdge G v w j, hj'.symm⟩, Subtype.ext he⟩

end Martin.Deletion
