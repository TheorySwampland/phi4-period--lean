import Martin.Signature
import Martin.Independence

/-!
# All rational relations of the raw Martin sequences

The family may contain repeated Martin sequences, unrelated vertex and edge
types, different loop numbers, and arbitrary deletion vertices. The criterion
is equality of the actual functions counting unordered labelled partitions.
No equality of graph periods enters either direction.
-/

open Filter ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Classical

namespace Martin

variable {ι : Type*} {V E : ι → Type*} [∀ i, Finite (V i)] [∀ i, Finite (E i)]
    (s : Finset ι) (G : (i : ι) → Graph (V i) (E i))
    (hG : ∀ i ∈ s, IsPrimitiveCompletion (G i)) (v : (i : ι) → (G i).vertexSet)

include hG

/-- An eventual polynomial-weighted relation on one residue class is equivalent
to cancellation of the coefficient polynomials in each whole Martin class. -/
theorem martin_polynomial_relation (P : ι → Polynomial ℚ) (q a : ℕ) (hq : 0 < q) :
    (∀ᶠ n : ℕ in atTop, n ≡ a [MOD q] →
      ∑ i ∈ s, (P i).eval ↑n * (martinTerm ((G i).deleteVerts {(v i).val}) n : ℚ) = 0) ↔
    ∀ z : ℕ → ℕ, ∑ i ∈ s with martinTerm ((G i).deleteVerts {(v i).val}) = z, P i = 0 := by
  let H (i : ι) := (G i).deleteVerts {(v i).val}
  let M (i : ι) := martinTerm (H i)
  let d (i : ι) := 2 * ((G i).vertexSet.ncard - 2)
  let Φ (i : ι) := phi (H i)
  constructor
  · intro h z
    have hp (i : ι) (hi : i ∈ s) := moments_pos_deletion (G i) (hG i hi) (v i)
    have h' : ∀ᶠ n : ℕ in atTop, n ≡ a [MOD q] →
        ∑ i ∈ s, (n.factorial : ℚ) ^ d i * ((P i).eval ↑n * moments (Φ i) n) = 0 := by
      filter_upwards [h] with n hn ha
      calc
        _ = ((2 * n).factorial : ℚ) *
            ∑ i ∈ s, (P i).eval ↑n * (M i n : ℚ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [mul_left_comm, mul_left_comm ((2 * n).factorial : ℚ),
            show ((2 * n).factorial : ℚ) * (M i n : ℚ) =
              (n.factorial : ℚ) ^ d i * moments (Φ i) n from
                martin_moments_deletion (G i) (hG i hi) (v i) n]
        _ = 0 := by rw [show (∑ i ∈ s, (P i).eval ↑n * (M i n : ℚ)) = 0 from hn ha, mul_zero]
    by_cases hex : ∃ j ∈ s, M j = z
    · obtain ⟨j, hj, rfl⟩ := hex
      have eq : s.filter (fun i => M i = M j) =
          s.filter (fun i => d i = d j ∧ moments (Φ i) = moments (Φ j)) := by
        refine Finset.filter_congr fun i hi => ?_
        rw [show M i = M j ↔ (G i).vertexSet.ncard = (G j).vertexSet.ncard ∧
              moments (Φ i) = moments (Φ j) from
          martin_function_eq_iff (G i) (hG i hi) (v i) (G j) (hG j hj) (v j)]
        have h₁ := (hG i hi).1
        have h₂ := (hG j hj).1
        exact and_congr (by dsimp [d]; omega) Iff.rfl
      change ∑ i ∈ s with M i = M j, P i = 0
      rw [eq]
      exact positive_moment_cancellation s Φ d P hp q a hq h' _ _
    · push Not at hex
      change ∑ i ∈ s with M i = z, P i = 0
      rw [Finset.filter_false_of_mem hex, Finset.sum_empty]
  · exact fun h => Eventually.of_forall fun n _ => sequence_cancel s M Nat.cast P h n

/-- **Classification over ℚ(X).** All eventual relations on a single arithmetic
progression are exactly formal cancellations among identical raw Martin sequences. -/
theorem martin_rational_relation (P : ι → RatFunc ℚ) (q a : ℕ) (hq : 0 < q) :
    (∀ᶠ n : ℕ in atTop, n ≡ a [MOD q] →
      ∑ i ∈ s, RatFunc.eval (RingHom.id ℚ) ↑n (P i) *
        (martinTerm ((G i).deleteVerts {(v i).val}) n : ℚ) = 0) ↔
    ∀ z : ℕ → ℕ, ∑ i ∈ s with martinTerm ((G i).deleteVerts {(v i).val}) = z, P i = 0 := by
  obtain ⟨Q, heval, hsum⟩ := clear_ratFunc_relation s P
    (fun i n => (martinTerm ((G i).deleteVerts {(v i).val}) n : ℚ))
  constructor
  · intro h z
    apply (hsum _ (Finset.filter_subset _ _)).mp
    apply (martin_polynomial_relation s G hG v Q q a hq).mp _ z
    filter_upwards [h, heval] with n hn he ha
    exact (he s (Finset.Subset.refl _)).mpr (hn ha)
  · intro h
    have h' := (martin_polynomial_relation s G hG v Q q a hq).mpr
      (fun z => (hsum _ (Finset.filter_subset _ _)).mpr (h z))
    filter_upwards [h', heval] with n hn he ha
    exact (he s (Finset.Subset.refl _)).mp (hn ha)

/-- Pairwise different positive-index Martin sequences are linearly independent
over rational functions even on a tail of one arithmetic progression. -/
theorem martin_independence (P : ι → RatFunc ℚ) (q a : ℕ) (hq : 0 < q)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ r : ℕ, 1 ≤ r ∧
      martinTerm ((G i).deleteVerts {(v i).val}) r ≠ martinTerm ((G j).deleteVerts {(v j).val}) r)
    (h : ∀ᶠ n : ℕ in atTop, n ≡ a [MOD q] →
      ∑ i ∈ s, RatFunc.eval (RingHom.id ℚ) ↑n (P i) *
        (martinTerm ((G i).deleteVerts {(v i).val}) n : ℚ) = 0) :
    ∀ i ∈ s, P i = 0 := by
  intro i hi
  let M (j : ι) := martinTerm ((G j).deleteVerts {(v j).val})
  have eq : s.filter (fun j => M j = M i) = {i} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hj, he⟩ => ?_, by rintro rfl; exact ⟨hi, rfl⟩⟩
    by_contra hji
    obtain ⟨r, _, hr⟩ := hd j hj i hi hji
    exact hr (congrFun he r)
  have hz := (martin_rational_relation s G hG v P q a hq).mp h (M i)
  change ∑ j ∈ s with M j = M i, P j = 0 at hz
  rwa [eq, Finset.sum_singleton] at hz

end Martin
