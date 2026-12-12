import Martin.Saddle.Support
import Martin.Saddle.Estimate
import Martin.Signature

/-!
# Recovering dimension and the positive minimum

The range is taken on the whole positive real chart from the Atlas Symanzik
definition. A coincidence of normalized moments on unboundedly many square
indices determines the chart dimension and the minimum. Equality of *all*
moments therefore also recovers the correct factorial normalization.
-/

noncomputable section
open Filter ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Classical

namespace Martin

section Chart

variable {V E : Type*} [Finite V] [Fintype E]

/-- Values of Ψ² divided by the product of the free edge coordinates,
with the chosen edge fixed to one. -/
def positiveValues (H : Graph V E) (e : H.edgeSet) : Set ℝ :=
  (fun x : FreeEdge H e → ℝ => symanzik H (chartParameter H e x) ^ 2 / ∏ i, x i) ''
    {x | ∀ i, 0 < x i}

theorem positiveValues_eq_range (H : Graph V E) (e : H.edgeSet) :
    positiveValues H e = Set.range (Saddle.value (Saddle.steps H e)) := by
  ext c
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i => Real.log (x i), ?_⟩
    rw [Saddle.value_steps_symanzik]
    simp only [Real.exp_log (hx _)]
  · rintro ⟨x, rfl⟩
    exact ⟨fun i => Real.exp (x i), fun _ => Real.exp_pos _,
      (Saddle.value_steps_symanzik H e x).symm⟩

/-- Existence of a positive minimum and square-index two-sided estimates
with dimension exactly the number of free edge parameters. -/
theorem chart_scale (G : Graph V E) (hG : IsPrimitiveCompletion G)
    (v : G.vertexSet) (e : (G.deleteVerts {v.val}).edgeSet) :
    let H := G.deleteVerts {v.val}
    ∃ c : ℝ, IsLeast (positiveValues H e) c ∧
      Saddle.Scale (moments (phiChart H e)) c (Nat.card (FreeEdge H e)) := by
  let H := G.deleteVerts {v.val}
  let u := Saddle.steps H e
  have hv := Saddle.rich_steps G hG v e
  obtain ⟨x, hx⟩ := Saddle.exists_minimum u hv
  refine ⟨Saddle.value u x, ?_, ?_⟩
  · rw [positiveValues_eq_range]
    exact ⟨⟨x, rfl⟩, by rintro _ ⟨y, rfl⟩; exact hx y⟩
  · rw [Nat.card_eq_fintype_card, ← Saddle.poly_steps]
    exact Saddle.scale_at_minimum u (Saddle.small_steps H e) hv x hx

/-- The dimension and the minimum agree as soon as there are infinitely
many coincidences along squares. No equality of periods is inferred. -/
theorem dimension_minimum {W D : Type*} [Finite W] [Fintype D]
    (G : Graph V E) (hG : IsPrimitiveCompletion G) (v : G.vertexSet)
    (e : (G.deleteVerts {v.val}).edgeSet)
    (K : Graph W D) (hK : IsPrimitiveCompletion K) (w : K.vertexSet)
    (d : (K.deleteVerts {w.val}).edgeSet)
    (h : ∃ᶠ t : ℕ in atTop,
      moments (phiChart (G.deleteVerts {v.val}) e) (t ^ 2) =
      moments (phiChart (K.deleteVerts {w.val}) d) (t ^ 2)) :
    Nat.card (FreeEdge (G.deleteVerts {v.val}) e) =
      Nat.card (FreeEdge (K.deleteVerts {w.val}) d) ∧
    G.vertexSet.ncard = K.vertexSet.ncard ∧
    ∃ c : ℝ, 0 < c ∧ IsLeast (positiveValues (G.deleteVerts {v.val}) e) c ∧
      IsLeast (positiveValues (K.deleteVerts {w.val}) d) c := by
  obtain ⟨c, hc, hc'⟩ := chart_scale G hG v e
  obtain ⟨b, hb, hb'⟩ := chart_scale K hK w d
  obtain ⟨rfl, he⟩ := hc'.eq_of_frequently_eq hb' h
  refine ⟨he, ?_, _, hc'.1, hc, hb⟩
  rw [card_freeEdge_deletion G hG v e, card_freeEdge_deletion K hK w d] at he
  have h₁ := hG.1
  have h₂ := hK.1
  omega

end Chart

variable {V E W D : Type*} [Finite V] [Finite E] [Finite W] [Finite D]
    (G : Graph V E) (hG : IsPrimitiveCompletion G) (v : G.vertexSet)
    (K : Graph W D) (hK : IsPrimitiveCompletion K) (w : K.vertexSet)

include hG

theorem deletion_edge_nonempty : (G.deleteVerts {v.val}).edgeSet.Nonempty := by
  apply (Set.ncard_pos (Set.toFinite _)).mp
  rw [edge_deletion G hG v]
  have := hG.1
  omega

/-- Dropping the fixed exponent preserves the full moment sequence. -/
theorem moments_chart_deletion (e : (G.deleteVerts {v.val}).edgeSet) :
    moments (phiChart (G.deleteVerts {v.val}) e) = moments (phi (G.deleteVerts {v.val})) :=
  funext (moments_phiChart _ e (by
    rw [edge_deletion G hG v, vertex_deletion G hG v, Nat.sub_sub]))

include hK

theorem size_of_moments
    (h : moments (phi (G.deleteVerts {v.val})) = moments (phi (K.deleteVerts {w.val}))) :
    G.vertexSet.ncard = K.vertexSet.ncard := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite D
  obtain ⟨a, ha⟩ := deletion_edge_nonempty G hG v
  obtain ⟨b, hb⟩ := deletion_edge_nonempty K hK w
  refine (dimension_minimum G hG v ⟨a, ha⟩ K hK w ⟨b, hb⟩ ?_).2.1
  exact Frequently.of_forall fun _ => by
    rw [moments_chart_deletion G hG v, moments_chart_deletion K hK w, h]

/-- The raw Martin sequence and the whole normalized moment sequence have
the same equality classes, even when graph sizes are initially unknown. -/
theorem martin_iff_moments :
    (∀ r : ℕ, 1 ≤ r →
      martinTerm (G.deleteVerts {v.val}) r = martinTerm (K.deleteVerts {w.val}) r) ↔
    moments (phi (G.deleteVerts {v.val})) = moments (phi (K.deleteVerts {w.val})) := by
  rw [martin_eq_iff_size_moments G hG v K hK w]
  exact ⟨And.right, fun h => ⟨size_of_moments G hG v K hK w h, h⟩⟩

/-- The same criterion with each chart chosen independently. -/
theorem martin_iff_chart
    (e : (G.deleteVerts {v.val}).edgeSet) (d : (K.deleteVerts {w.val}).edgeSet) :
    (∀ r : ℕ, 1 ≤ r →
      martinTerm (G.deleteVerts {v.val}) r = martinTerm (K.deleteVerts {w.val}) r) ↔
    moments (phiChart (G.deleteVerts {v.val}) e) =
      moments (phiChart (K.deleteVerts {w.val}) d) := by
  rw [moments_chart_deletion G hG v, moments_chart_deletion K hK w,
    martin_iff_moments G hG v K hK w]

end Martin
