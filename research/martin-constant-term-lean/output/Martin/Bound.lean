import Martin.Count
import Martin.Packing

/-!
# Bounds for balanced tuples

A complementary pair of distinct trees gives a different balanced tuple for every
choice of the slots containing the first tree. Forgetting the balance condition
gives an upper bound by all tuples. Both constructions include the empty tuple.
-/

open ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Classical Graph

namespace Martin

variable {V E : Type*} [Finite V]

/-- Choose the slots occupied by a tree and fill all remaining slots with its complement. -/
theorem balanced_pair {H : Graph V E} (A B : Tree H) (hd : Disjoint A.val B.val)
    (hu : (↑(A.val ∪ B.val) : Set E) = H.edgeSet)
    {r : ℕ} (S : Finset (Fin (2 * r))) (hS : S.card = r) :
    Balanced (fun i => if i ∈ S then A else B) := by
  intro e he
  rw [← hu, Finset.mem_coe, Finset.mem_union] at he
  unfold Occ
  rw [Nat.card_eq_fintype_card]
  rcases he with ha | hb
  · have hb : e ∉ B.val := Finset.disjoint_left.mp hd ha
    refine Eq.trans (Fintype.card_of_subtype S ?_) hS
    intro i
    by_cases hi : i ∈ S <;> simp [hi, ha, hb]
  · have ha : e ∉ A.val := Finset.disjoint_left.mp hd.symm hb
    refine Eq.trans (Fintype.card_of_subtype Sᶜ ?_) ?_
    · intro i
      by_cases hi : i ∈ S <;> simp [hi, ha, hb]
    · rw [Finset.card_compl, Fintype.card_fin, hS]
      omega

variable [Finite E]

/-- The choices of the slots are recoverable since the two trees are distinct. -/
theorem choose_le_tupleCount {H : Graph V E} (A B : Tree H) (hne : A ≠ B)
    (hd : Disjoint A.val B.val) (hu : (↑(A.val ∪ B.val) : Set E) = H.edgeSet)
    (r : ℕ) : (2 * r).choose r ≤ tupleCount H r := by
  let f : {S : Finset (Fin (2 * r)) // S.card = r} →
      {T : Fin (2 * r) → Tree H // Balanced T} :=
    fun S => ⟨fun i => if i ∈ S.val then A else B, balanced_pair A B hd hu S.val S.property⟩
  have inj : Function.Injective f := by
    intro S T h
    apply Subtype.ext
    ext i
    have hi := congrFun (congrArg Subtype.val h) i
    change (if i ∈ S.val then A else B) = (if i ∈ T.val then A else B) at hi
    by_cases hs : i ∈ S.val <;> by_cases ht : i ∈ T.val <;> simp [hs, ht, hne, hne.symm] at hi ⊢
  simpa only [Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin, tupleCount]
    using Nat.card_le_card_of_injective f inj

/-- An upper bound that also applies to arbitrary finite multigraphs. -/
theorem tupleCount_le (H : Graph V E) (r : ℕ) :
    tupleCount H r ≤ (Nat.card (Tree H)) ^ (2 * r) := by
  calc
    _ ≤ Nat.card (Fin (2 * r) → Tree H) :=
      Nat.card_le_card_of_injective (fun T : {T : Fin (2 * r) → Tree H // Balanced T} => T.val)
        Subtype.val_injective
    _ = _ := by rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]

theorem choose_le_tupleCount_deletion (G : Graph V E) (hG : IsPrimitiveCompletion G)
    (v : G.vertexSet) (r : ℕ) :
    (2 * r).choose r ≤ tupleCount (G.deleteVerts {v.val}) r := by
  obtain ⟨A, B, hd, hu⟩ := complementary_trees_deletion G hG v
  refine choose_le_tupleCount A B ?_ hd hu r
  intro h
  subst B
  have hcard := A.property.2.1
  rw [vertex_deletion G hG v] at hcard
  have hsize := hG.1
  obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < A.val.card by omega)
  exact Finset.disjoint_left.mp hd he he

theorem tupleCount_pos_deletion (G : Graph V E) (hG : IsPrimitiveCompletion G)
    (v : G.vertexSet) (r : ℕ) :
    0 < tupleCount (G.deleteVerts {v.val}) r :=
  (Nat.choose_pos (by omega)).trans_le (choose_le_tupleCount_deletion G hG v r)

theorem moments_pos_deletion (G : Graph V E) (hG : IsPrimitiveCompletion G)
    (v : G.vertexSet) (r : ℕ) :
    0 < moments (phi (G.deleteVerts {v.val})) r := by
  rw [moments_phi, Nat.cast_pos]
  exact tupleCount_pos_deletion G hG v r

theorem martinTerm_pos_deletion (G : Graph V E) (hG : IsPrimitiveCompletion G)
    (v : G.vertexSet) (r : ℕ) :
    0 < martinTerm (G.deleteVerts {v.val}) r := by
  rw [← mul_pos_iff_of_pos_left (Nat.factorial_pos (2 * r)), martin_count_deletion G hG v r]
  exact Nat.mul_pos (pow_pos (Nat.factorial_pos r) _) (tupleCount_pos_deletion G hG v r)

end Martin
