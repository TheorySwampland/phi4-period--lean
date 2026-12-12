import Martin.Dimension
import Martin.Relation
import Martin.Deletion

/-!
# From weighted chart moments to Martin classes

The normalized sequences can now be replaced by the raw Atlas equivalence
classes in the grouping theorem. This uses the dimension estimate, unlike
the general Laurent grouping theorem. All conclusions are about sequences.
-/

open Filter ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Classical

namespace Martin

section Pair

variable {V E W D : Type*} [Finite V] [Finite E] [Finite W] [Finite D]
    (G : Graph V E) (hG : IsPrimitiveCompletion G) (v : G.vertexSet)
    (e : (G.deleteVerts {v.val}).edgeSet)
    (K : Graph W D) (hK : IsPrimitiveCompletion K) (w : K.vertexSet)
    (f : (K.deleteVerts {w.val}).edgeSet)

include hG

theorem moments_chart_pos (m : ℕ) :
    0 < moments (phiChart (G.deleteVerts {v.val}) e) m := by
  rw [moments_chart_deletion G hG v e]
  exact moments_pos_deletion G hG v m

include hK

theorem martin_function_iff_chart :
    martinTerm (G.deleteVerts {v.val}) = martinTerm (K.deleteVerts {w.val}) ↔
      moments (phiChart (G.deleteVerts {v.val}) e) =
      moments (phiChart (K.deleteVerts {w.val}) f) := by
  rw [← martin_iff_chart G hG v K hK w e f, ← martin_tail_deletion G hG v K hK w]
  exact ⟨fun h => Eventually.of_forall (congrFun h),
    fun h => funext (martin_tail _ _ (deletion_two_le G hG v) (deletion_two_le K hK w) h)⟩

/-- A single eventual residue class of chart moments decides equality of
the entire original Martin sequences, without an equal-size assumption. -/
theorem martin_iff_chart_progression (q a : ℕ) (hq : 0 < q) :
    (∀ r : ℕ, 1 ≤ r →
      martinTerm (G.deleteVerts {v.val}) r = martinTerm (K.deleteVerts {w.val}) r) ↔
    (∀ᶠ n : ℕ in atTop, n ≡ a [MOD q] →
      moments (phiChart (G.deleteVerts {v.val}) e) n =
        moments (phiChart (K.deleteVerts {w.val}) f) n) := by
  rw [martin_iff_chart G hG v K hK w e f]
  exact ⟨fun h => Eventually.of_forall fun n _ => congrFun h n,
    moments_eq_of_progression _ _ (moments_chart_pos G hG v e)
      (moments_chart_pos K hK w f) q a hq⟩

end Pair

section Family

variable {ι : Type*} {V E : ι → Type*} [∀ i, Finite (V i)] [∀ i, Finite (E i)]
    (s : Finset ι) (G : (i : ι) → Graph (V i) (E i))
    (hG : ∀ i ∈ s, IsPrimitiveCompletion (G i)) (v : (i : ι) → (G i).vertexSet)
    (e : (i : ι) → ((G i).deleteVerts {(v i).val}).edgeSet)
    (b : (i : ι) → Laurent (FreeEdge ((G i).deleteVerts {(v i).val}) (e i)))

include hG

/-- With polynomial weights, the cancellation holds even at earlier indices
of the same residue class, as soon as all shifts have been reached.
The factorial powers are optional and may vary across the family. -/
theorem martin_chart_grouping (k d : ι → ℕ) (P : ι → Polynomial ℚ)
    (q a : ℕ) (hq : 0 < q)
    (h : ∀ᶠ n : ℕ in atTop, n ≡ a [MOD q] →
      ∑ i ∈ s, (n.factorial : ℚ) ^ d i *
        term (phiChart ((G i).deleteVerts {(v i).val}) (e i)) (b i) (k i) (P i) n = 0)
    (r : ℕ) (hr : ∀ i ∈ s, k i ≤ r) (ha : r ≡ a [MOD q]) (l : ℕ) (z : ℕ → ℕ) :
    ∑ i ∈ s with d i = l ∧ martinTerm ((G i).deleteVerts {(v i).val}) = z,
      term (phiChart ((G i).deleteVerts {(v i).val}) (e i)) (b i) (k i) (P i) r = 0 := by
  let H i := (G i).deleteVerts {(v i).val}
  let M i := martinTerm (H i)
  let Φ i := phiChart (H i) (e i)
  by_cases hex : ∃ j ∈ s, M j = z
  · obtain ⟨j, hj, rfl⟩ := hex
    have heq : s.filter (fun i => d i = l ∧ martinTerm (H i) = M j) =
        s.filter (fun i => d i = l ∧ moments (Φ i) = moments (Φ j)) :=
      Finset.filter_congr fun i hi => and_congr Iff.rfl (martin_function_iff_chart
        (G i) (hG i hi) (v i) (e i) (G j) (hG j hj) (v j) (e j))
    rw [heq]
    exact factorial_grouping_progression s Φ b k d P
      (fun i hi => moments_chart_pos (G i) (hG i hi) (v i) (e i)) q a hq h l _ r hr ha
  · push Not at hex
    rw [Finset.filter_false_of_mem (fun i hi h => hex i hi h.2), Finset.sum_empty]

/-- With arbitrary rational function weights, a common tail works for every
whole Martin class. Only finitely many possible poles need to be discarded. -/
theorem martin_chart_grouping_ratFunc (k : ι → ℕ) (P : ι → RatFunc ℚ)
    (h : ∀ᶠ n : ℕ in atTop, ∑ i ∈ s,
      RatFunc.eval (RingHom.id ℚ) ↑n (P i) *
        ct (b i * phiChart ((G i).deleteVerts {(v i).val}) (e i) ^ (n - k i)) = 0) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℕ → ℕ,
      ∑ i ∈ s with martinTerm ((G i).deleteVerts {(v i).val}) = z,
        RatFunc.eval (RingHom.id ℚ) ↑n (P i) *
          ct (b i * phiChart ((G i).deleteVerts {(v i).val}) (e i) ^ (n - k i)) = 0 := by
  let H i := (G i).deleteVerts {(v i).val}
  let M i := martinTerm (H i)
  let Φ i := phiChart (H i) (e i)
  filter_upwards [constant_term_grouping_ratFunc s Φ b k P h] with n hn z
  by_cases hex : ∃ j ∈ s, M j = z
  · obtain ⟨j, hj, rfl⟩ := hex
    have heq : s.filter (fun i => martinTerm (H i) = M j) =
        s.filter (fun i => moments (Φ i) = moments (Φ j)) :=
      Finset.filter_congr fun i hi => martin_function_iff_chart
        (G i) (hG i hi) (v i) (e i) (G j) (hG j hj) (v j) (e j)
    rw [heq]
    exact hn _
  · push Not at hex
    rw [Finset.filter_false_of_mem hex, Finset.sum_empty]

end Family
end Martin
