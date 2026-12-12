import Martin.Deletion.Pair

/-!
# Orientations of the two deletions

On a shared edge either end determines the other by uniqueness of the ends
of a labelled edge. On an edge surviving just one deletion the initial end
is forced, since the opposite end must be the root. The same construction
therefore works on both sides after exchanging the two ends on shared edges.
-/

noncomputable section
open scoped Classical Graph

namespace Martin.Deletion

variable {V E : Type*} {G : Graph V E} {v w : V}

/-- An incident vertex on each shared edge specifies the entire ordered pair. -/
private theorem choice_of_initial (s : Shared G v w → Interior G v w)
    (hs : ∀ z, G.Inc z.val (s z).val) :
    ∃! d : Choice G v w, ∀ z, (d z).val.1 = s z := by
  have other (z : Shared G v w) : ∃ u : Interior G v w, G.IsLink z.val (s z).val u.val := by
    obtain ⟨y, hy⟩ := hs z
    have hv := ((Graph.IsSubgraph.isLink_iff Graph.deleteVerts_le z.property.1).mpr hy).right_mem
    have hw := ((Graph.IsSubgraph.isLink_iff Graph.deleteVerts_le z.property.2).mpr hy).right_mem
    rw [Graph.vertexSet_deleteVerts] at hv hw
    exact ⟨⟨y, hy.right_mem, hv.2, hw.2⟩, hy⟩
  choose t ht using other
  refine ⟨fun z => ⟨(s z, t z), ht z⟩, fun _ => rfl, ?_⟩
  intro d hd
  funext z
  apply Subtype.ext
  refine Prod.ext (hd z) ?_
  have hdz := (d z).property
  rw [hd z] at hdz
  exact Subtype.ext (hdz.right_unique (ht z))

/-- Two different interior ends would put the edge in both deletions. -/
private theorem forced_end {e : E} {u t : Interior G v w}
    (hu : G.Inc e u.val) (ht : G.Inc e t.val)
    (he : ¬ ∃ z : Shared G v w, z.val = e) : u = t := by
  by_contra hne
  obtain ⟨y, hy⟩ := hu
  have hty := ht.eq_of_isLink_of_ne_left hy (fun h => hne (Subtype.ext h.symm))
  rw [← hty] at hy
  have hv : e ∈ E(G.deleteVerts {v}) :=
    ((G.deleteVerts_isLink {v}).mpr ⟨hy, u.property.2.1, t.property.2.1⟩).edge_mem
  have hw : e ∈ E(G.deleteVerts {w}) :=
    ((G.deleteVerts_isLink {w}).mpr ⟨hy, u.property.2.2, t.property.2.2⟩).edge_mem
  exact he ⟨⟨e, hv, hw⟩, rfl⟩

/-- Extend the prescribed order on shared edges to all edges of one side. -/
private theorem extend_order (H : Graph V E) (ρ : V) (hH : H ≤ G) (hρ : ρ ∈ H.vertexSet)
    (hl : ∀ e x, ¬ G.IsLink e x x)
    (hc : Set.range (Subtype.val : Interior G v w → V) = H.vertexSet \ {ρ})
    (j : Shared G v w → H.edgeSet) (hj : ∀ z, (j z).val = z.val)
    (order : Choice G v w ≃ Choice G v w) :
    ∃ S : Choice G v w → H.edgeSet → Interior G v w,
      Side H ρ Subtype.val j S (fun d z => (order d z).val.2) ∧
      ∀ d z, S d (j z) = (order d z).val.1 := by
  have inj : Function.Injective j := by
    intro z t h
    apply Subtype.ext
    rw [← hj z, ← hj t, h]
  have interior (x : V) (hx : x ∈ H.vertexSet) (hne : x ≠ ρ) :
      x ∈ Set.range (Subtype.val : Interior G v w → V) := by
    rw [hc]
    exact ⟨hx, hne⟩
  have initial (e : H.edgeSet) : ∃ u : Interior G v w, G.Inc e.val u.val := by
    obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet e.property
    by_cases hx : x = ρ
    · have hy : y ≠ ρ := fun h => hl e.val ρ (by simpa only [hx, h] using hxy.mono hH)
      obtain ⟨u, hu⟩ := interior y hxy.right_mem hy
      exact ⟨u, hu.symm ▸ (hxy.mono hH).inc_right⟩
    · obtain ⟨u, hu⟩ := interior x hxy.left_mem hx
      exact ⟨u, hu.symm ▸ (hxy.mono hH).inc_left⟩
  let S (d : Choice G v w) (e : H.edgeSet) : Interior G v w :=
    if h : ∃ z, j z = e then (order d h.choose).val.1 else (initial e).choose
  have on_shared (d : Choice G v w) (z : Shared G v w) : S d (j z) = (order d z).val.1 := by
    have h : ∃ t, j t = j z := ⟨z, rfl⟩
    unfold S
    rw [dite_eq_left h, inj h.choose_spec]
  have incident (d : Choice G v w) (e : H.edgeSet) : G.Inc e.val (S d e).val := by
    by_cases he : ∃ z, j z = e
    · obtain ⟨z, rfl⟩ := he
      rw [on_shared, hj]
      exact (order d z).property.inc_left
    · unfold S
      rw [dite_eq_right he]
      exact (initial e).choose_spec
  have unique (e : H.edgeSet) (he : ¬ ∃ z, j z = e)
      (u t : Interior G v w) (hu : G.Inc e.val u.val) (ht : G.Inc e.val t.val) : u = t := by
    apply forced_end hu ht
    rintro ⟨z, hz⟩
    exact he ⟨z, Subtype.ext ((hj z).trans hz)⟩
  refine ⟨S, ⟨hρ, Subtype.val_injective, hc, fun e x hx => hl e x (hx.mono hH), inj,
    ?_, ?_, ?_⟩, on_shared⟩
  · intro d z
    rw [on_shared]
    intro h
    have hz := (order d z).property
    rw [h] at hz
    exact hl _ _ hz
  · intro d e u
    rw [Graph.IsSubgraph.inc_congr hH e.property]
    constructor
    · intro hu
      by_cases he : ∃ z, j z = e
      · obtain ⟨z, rfl⟩ := he
        rw [hj] at hu
        rcases hu.eq_or_eq_of_isLink (order d z).property with ha | hb
        · exact Or.inl ((Subtype.ext ha).trans (on_shared d z).symm)
        · exact Or.inr ⟨z, rfl, Subtype.ext hb⟩
      · exact Or.inl (unique e he _ _ hu (incident d e))
    · rintro (rfl | ⟨z, rfl, rfl⟩)
      · exact incident d e
      · rw [hj]
        exact (order d z).property.inc_right
  · intro s hs
    have hinit (z : Shared G v w) : G.Inc z.val (s (j z)).val := by
      have hz := (hs (j z)).mono hH
      rwa [hj] at hz
    obtain ⟨d, hd, hd'⟩ := choice_of_initial (s ∘ j) hinit
    refine ⟨order.symm d, ?_, ?_⟩
    · funext e
      by_cases he : ∃ z, j z = e
      · obtain ⟨z, rfl⟩ := he
        rw [on_shared, order.apply_symm_apply]
        exact hd z
      · exact unique e he _ _ (incident _ _) ((hs e).mono hH)
    · intro c h
      apply order.injective
      rw [order.apply_symm_apply]
      exact hd' _ fun z => (on_shared c z).symm.trans (congrFun h (j z))

private def flipChoice : Choice G v w ≃ Choice G v w where
  toFun d z := ⟨((d z).val.2, (d z).val.1), (d z).property.symm⟩
  invFun d z := ⟨((d z).val.2, (d z).val.1), (d z).property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The two rooted decompletions use opposite initial ends on every shared edge. -/
theorem exists_sides [Finite V] [Finite E] (G : Graph V E) (v w : V)
    (hv : v ∈ G.vertexSet) (hw : w ∈ G.vertexSet) (hne : v ≠ w)
    (hl : ∀ e x, ¬ G.IsLink e x x) :
    ∃ (S : Choice G v w → (G.deleteVerts {v}).edgeSet → Interior G v w)
      (T : Choice G v w → (G.deleteVerts {w}).edgeSet → Interior G v w),
      Side (G.deleteVerts {v}) w Subtype.val (leftEdge G v w) S (fun d => T d ∘ rightEdge G v w) ∧
      Side (G.deleteVerts {w}) v Subtype.val (rightEdge G v w) T (fun d => S d ∘ leftEdge G v w) := by
  have hL : Set.range (Subtype.val : Interior G v w → V) =
      (G.deleteVerts {v}).vertexSet \ {w} := by
    rw [Subtype.range_val_subtype, Graph.vertexSet_deleteVerts]
    ext x
    exact and_assoc.symm
  have hR : Set.range (Subtype.val : Interior G v w → V) =
      (G.deleteVerts {w}).vertexSet \ {v} := by
    rw [Subtype.range_val_subtype, Graph.vertexSet_deleteVerts]
    ext x
    exact (and_congr_right fun _ => and_comm).trans and_assoc.symm
  obtain ⟨S, hS, hSj⟩ := extend_order (G.deleteVerts {v}) w Graph.deleteVerts_le
    (by simp [hw, hne.symm]) hl hL (leftEdge G v w) (fun _ => rfl) (Equiv.refl _)
  obtain ⟨T, hT, hTj⟩ := extend_order (G.deleteVerts {w}) v Graph.deleteVerts_le
    (by simp [hv, hne]) hl hR (rightEdge G v w) (fun _ => rfl) flipChoice
  have hST : (fun d => T d ∘ rightEdge G v w) = (fun d z => (d z).val.2) :=
    funext fun d => funext fun z => hTj d z
  have hTS : (fun d => S d ∘ leftEdge G v w) = (fun d z => (d z).val.1) :=
    funext fun d => funext fun z => hSj d z
  refine ⟨S, T, ?_, ?_⟩
  · rw [hST]
    exact hS
  · rw [hTS]
    exact hT

end Martin.Deletion
