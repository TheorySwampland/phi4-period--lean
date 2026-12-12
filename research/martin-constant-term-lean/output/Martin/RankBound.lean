import Martin.Rank
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# From induced edge bounds to a rank bound

Label each vertex by its evaluation functional on the space of potentials.
The labels agree across every selected edge. Summing sparsity over the nonempty
fibres pays for one dimension per label, and these evaluations separate potentials.
-/

open scoped Function

namespace Martin

variable {V E : Type*} [Finite V] [Finite E]

/-- Count selected edges inside the fibres of a surjective labelling. -/
private theorem count_inside_fibres (H : Graph V E)
    (hs : ∀ S : Set V, S.Nonempty → S ⊆ H.vertexSet →
      (H.induce S).edgeSet.ncard ≤ 2 * (S.ncard - 1))
    (s : Finset E) (hsub : (s : Set E) ⊆ H.edgeSet)
    {C : Type*} [Fintype C] (c : H.vertexSet → C) (hc : Function.Surjective c)
    (hlink : ∀ e ∈ s, ∀ x y : H.vertexSet, H.IsLink e x.val y.val → c x = c y) :
    s.card + 2 * Fintype.card C ≤ 2 * H.vertexSet.ncard := by
  let B : C → Set V := fun i => {x | ∃ hx : x ∈ H.vertexSet, c ⟨x, hx⟩ = i}
  have hpart : Pairwise (Disjoint on B) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨hx, hi⟩ ⟨_, hj⟩
    exact hij (hi.symm.trans hj)
  have hcover : (⋃ i, B i) = H.vertexSet := by
    ext x
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨c ⟨x, hx⟩, hx, rfl⟩⟩
  have hsum : (∑ i, (B i).ncard) = H.vertexSet.ncard := by
    rw [← hcover, Set.ncard_iUnion_of_finite (fun i => Set.toFinite (B i)) hpart,
      finsum_eq_sum_of_fintype]
  have hedge : (s : Set E) ⊆ ⋃ i, (H.induce (B i)).edgeSet := by
    intro e he
    obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet (hsub he)
    have heq := hlink e he ⟨x, hxy.left_mem⟩ ⟨y, hxy.right_mem⟩ hxy
    exact Set.mem_iUnion.mpr ⟨c ⟨y, hxy.right_mem⟩, x, y, hxy,
      ⟨hxy.left_mem, heq⟩, ⟨hxy.right_mem, rfl⟩⟩
  have hcount := (Set.ncard_mono hedge).trans
    (Set.ncard_iUnion_le_of_fintype fun i => (H.induce (B i)).edgeSet)
  rw [Set.ncard_coe_finset] at hcount
  have hlocal (i : C) : (H.induce (B i)).edgeSet.ncard + 2 ≤ 2 * (B i).ncard := by
    obtain ⟨x, hx⟩ := hc i
    have hne : (B i).Nonempty := ⟨x.val, x.property, hx⟩
    have hpos := (Set.ncard_pos (Set.toFinite (B i))).mpr hne
    have hbound := hs (B i) hne (fun _ h => h.choose)
    omega
  have htotal := Finset.sum_le_sum (s := Finset.univ) fun i _ => hlocal i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Finset.mul_sum, hsum] at htotal
  omega

/-- The induced edge bound implies the two-colour rank inequality on every edge subset. -/
theorem card_le_twice_edgeRank (H : Graph V E)
    (hs : ∀ S : Set V, S.Nonempty → S ⊆ H.vertexSet →
      (H.induce S).edgeSet.ncard ≤ 2 * (S.ncard - 1))
    (s : Finset E) (hsub : (s : Set E) ⊆ H.edgeSet) :
    s.card ≤ 2 * edgeRank H s := by
  let ev : H.vertexSet → (potential H s → ℚ) := fun x f => f.val x
  let : Fintype (Set.range ev) := Fintype.ofFinite _
  let c := Set.rangeFactorization ev
  have hlink : ∀ e ∈ s, ∀ x y : H.vertexSet, H.IsLink e x.val y.val → c x = c y := by
    intro e he x y hxy
    exact Subtype.ext (funext fun f => f.property e he x y hxy)
  have hcount := count_inside_fibres H hs s hsub c Set.rangeFactorization_surjective hlink
  let L : potential H s →ₗ[ℚ] (Set.range ev → ℚ) :=
    { toFun := fun f i => i.val f
      map_add' := by
        intro f g
        funext i
        rcases i with ⟨_, x, rfl⟩
        rfl
      map_smul' := by
        intro a f
        funext i
        rcases i with ⟨_, x, rfl⟩
        rfl }
  have hinj : Function.Injective L := by
    intro f g heq
    exact Subtype.ext (funext fun x => congrFun heq (c x))
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi] at hdim
  unfold edgeRank
  omega

end Martin
