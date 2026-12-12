import Martin.Count
import Martin.Chart

/-!
# The diagonal Symanzik coefficient and the projective Martin formula

The diagonal is taken only on the graph's actual edges. Coordinates belonging
to the ambient edge type but absent after deletion have prescribed exponent zero.
-/

open ResearchAtlas.Atlas0025MartinSequenceCompleteness

namespace Martin

variable {V E : Type*} [Finite V] [Finite E]

/-- Each actual edge has exponent `r` on the diagonal of the `2r`-th power. -/
theorem coeff_psi_pow (H : Graph V E) (r : ℕ) :
    (psi H ^ (2 * r)).coeff (r • edgeVector H) = (tupleCount H r : ℚ) := by
  rw [← moments_phi, moments, ct, phi, mul_pow, ← pow_mul,
    AddMonoidAlgebra.single_pow, AddMonoidAlgebra.coeff_mul_single_apply]
  simp

/-- Coefficient form of the counting identity for an arbitrary finite multigraph
with at least two actual vertices. -/
theorem martin_coefficient (H : Graph V E) (hV : 2 ≤ H.vertexSet.ncard) (r : ℕ) :
    ((2 * r).factorial : ℚ) * (martinTerm H r : ℚ) =
      (r.factorial : ℚ) ^ H.edgeSet.ncard * (psi H ^ (2 * r)).coeff (r • edgeVector H) := by
  rw [coeff_psi_pow]
  exact_mod_cast martin_count H hV r

/-- Panzer–Yeats' coefficient formula in the Atlas normalization. -/
theorem martin_coefficient_deletion (G : Graph V E) (hG : IsPrimitiveCompletion G)
    (v : G.vertexSet) (r : ℕ) :
    let H := G.deleteVerts {v.val}
    ((2 * r).factorial : ℚ) * (martinTerm H r : ℚ) =
      (r.factorial : ℚ) ^ (2 * (G.vertexSet.ncard - 2)) *
        (psi H ^ (2 * r)).coeff (r • edgeVector H) := by
  dsimp only
  rw [martin_coefficient _ (deletion_two_le G hG v), edge_deletion G hG v]

theorem card_freeEdge_deletion (G : Graph V E) (hG : IsPrimitiveCompletion G)
    (v : G.vertexSet) (e₀ : (G.deleteVerts {v.val}).edgeSet) :
    Nat.card (FreeEdge (G.deleteVerts {v.val}) e₀) = 2 * (G.vertexSet.ncard - 2) - 1 := by
  rw [card_freeEdge, edge_deletion G hG v]

/-- The same count in any projective chart, with no extra degree assumption. -/
theorem martin_chart_deletion (G : Graph V E) (hG : IsPrimitiveCompletion G)
    (v : G.vertexSet) (e₀ : (G.deleteVerts {v.val}).edgeSet) (r : ℕ) :
    ((2 * r).factorial : ℚ) * (martinTerm (G.deleteVerts {v.val}) r : ℚ) =
      (r.factorial : ℚ) ^ (2 * (G.vertexSet.ncard - 2)) *
        moments (phiChart (G.deleteVerts {v.val}) e₀) r := by
  have h : (G.deleteVerts {v.val}).edgeSet.ncard =
      2 * ((G.deleteVerts {v.val}).vertexSet.ncard - 1) := by
    rw [edge_deletion G hG v, vertex_deletion G hG v, Nat.sub_sub]
  rw [moments_phiChart _ _ h, martin_moments_deletion G hG v]

end Martin
