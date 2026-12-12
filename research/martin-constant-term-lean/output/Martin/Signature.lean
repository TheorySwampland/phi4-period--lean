import Martin.Tail
import Martin.Coefficient
import Martin.Bound

/-!
# The discrete invariants of a primitive completion

We compare actual graph sizes and all Laurent moments, retaining arbitrary
choices of vertex and of the edge used for the projective chart. The only
invariants compared here are sequences. No period equality is asserted.
-/

open Filter ResearchAtlas.Atlas0025MartinSequenceCompleteness

namespace Martin

variable {V E W D : Type*} [Finite V] [Finite E] [Finite W] [Finite D]
    (G : Graph V E) (hG : IsPrimitiveCompletion G) (v : G.vertexSet)
    (K : Graph W D) (hK : IsPrimitiveCompletion K) (w : K.vertexSet)

include hG hK

/-- The raw Atlas counts on a tail recover the whole sequence on positive indices. -/
theorem martin_tail_deletion :
    (∀ᶠ r : ℕ in atTop,
      martinTerm (G.deleteVerts {v.val}) r = martinTerm (K.deleteVerts {w.val}) r) ↔
    ∀ r : ℕ, 1 ≤ r →
      martinTerm (G.deleteVerts {v.val}) r = martinTerm (K.deleteVerts {w.val}) r := by
  constructor
  · intro h r _
    exact martin_tail _ _ (deletion_two_le G hG v) (deletion_two_le K hK w) h r
  · exact fun h => (eventually_ge_atTop 1).mono h

/-- The factorial exponent and the whole moment sequence are jointly determined
by the positive-index Martin sequence. This uses only a single positive moment
to rule out the exceptional sequence. -/
theorem martin_eq_iff_size_moments :
    (∀ r : ℕ, 1 ≤ r →
      martinTerm (G.deleteVerts {v.val}) r = martinTerm (K.deleteVerts {w.val}) r) ↔
    G.vertexSet.ncard = K.vertexSet.ncard ∧
      moments (phi (G.deleteVerts {v.val})) = moments (phi (K.deleteVerts {w.val})) := by
  constructor
  · intro h
    have he := (martin_tail_deletion G hG v K hK w).mpr h
    obtain ⟨hm, hd⟩ := factorial_moments_rigidity
      (phi (G.deleteVerts {v.val})) (phi (K.deleteVerts {w.val}))
      (G.deleteVerts {v.val}).edgeSet.ncard (K.deleteVerts {w.val}).edgeSet.ncard
      (he.mono fun r hr => (martinTerm_eq_iff_weighted_moments_eq _ _
        (deletion_two_le G hG v) (deletion_two_le K hK w) r).mp hr)
    refine ⟨?_, hm⟩
    rcases hd with heq | hz
    · rw [edge_deletion G hG v, edge_deletion K hK w] at heq
      have h₁ := hG.1
      have h₂ := hK.1
      omega
    · exact ((moments_pos_deletion G hG v 1).ne' (hz 1 Nat.one_pos)).elim
  · rintro ⟨he, hm⟩ r _
    have heq : (G.deleteVerts {v.val}).edgeSet.ncard = (K.deleteVerts {w.val}).edgeSet.ncard := by
      rw [edge_deletion G hG v, edge_deletion K hK w, he]
    exact (martinTerm_eq_iff_moments_eq _ _ (deletion_two_le G hG v)
      (deletion_two_le K hK w) heq r).mpr (congrFun hm r)

/-- Function equality, also including the common convention at zero. -/
theorem martin_function_eq_iff :
    martinTerm (G.deleteVerts {v.val}) = martinTerm (K.deleteVerts {w.val}) ↔
    G.vertexSet.ncard = K.vertexSet.ncard ∧
      moments (phi (G.deleteVerts {v.val})) = moments (phi (K.deleteVerts {w.val})) := by
  rw [← martin_eq_iff_size_moments G hG v K hK w, ← martin_tail_deletion G hG v K hK w]
  exact ⟨fun h => Eventually.of_forall (congrFun h),
    fun h => funext (martin_tail _ _ (deletion_two_le G hG v) (deletion_two_le K hK w) h)⟩

/-- One may work in either graph's arbitrary projective chart. -/
theorem martin_tail_iff_chart
    (e : (G.deleteVerts {v.val}).edgeSet) (d : (K.deleteVerts {w.val}).edgeSet) :
    (∀ᶠ r : ℕ in atTop,
      martinTerm (G.deleteVerts {v.val}) r = martinTerm (K.deleteVerts {w.val}) r) ↔
    G.vertexSet.ncard - 2 = K.vertexSet.ncard - 2 ∧
      moments (phiChart (G.deleteVerts {v.val}) e) =
        moments (phiChart (K.deleteVerts {w.val}) d) := by
  have he := funext (moments_phiChart _ e (by
    rw [edge_deletion G hG v, vertex_deletion G hG v, Nat.sub_sub]))
  have hd := funext (moments_phiChart _ d (by
    rw [edge_deletion K hK w, vertex_deletion K hK w, Nat.sub_sub]))
  rw [martin_tail_deletion G hG v K hK w, martin_eq_iff_size_moments G hG v K hK w, he, hd]
  have h₁ := hG.1
  have h₂ := hK.1
  exact and_congr (by omega) Iff.rfl

end Martin
