import Martin.Saddle.Replace
import Martin.Symanzik
import Martin.Projection
import Mathlib.Algebra.BigOperators.Fin

/-!
# Unit differences in the support of the graph Laurent polynomial

Collapsing the extra copy sends each tree to a tree of the original
graph. Within one tree the labels remain distinct. Across the pair, the
occurrence vector loses one copy of `b` and gains one copy of `a`, so the
complementary-edge convention gives exponent `δ_b - δ_a`.
-/

open ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Classical Graph

namespace Martin.Saddle

/-- Any map of labels preserving endpoints on a fixed vertex set is injective
on each spanning tree and sends it to a spanning tree. -/
theorem project_tree {V E D : Type*} [Finite V] (H : Graph V E) (K : Graph V D) (p : D → E)
    (hv : K.vertexSet = H.vertexSet) (hl : ∀ e x y, K.IsLink e x y → H.IsLink (p e) x y)
    (A : Tree K) :
    IsSpanningTree H (A.val.image p) ∧ Set.InjOn p (A.val : Set D) := by
  have hits (S : Set V) (hS : IsShore H S) : ∃ e ∈ A.val.image p, e ∈ H.edgeCut S := by
    obtain ⟨d, hd, x, y, hxy, hx, hy⟩ :=
      A.property.2.2 S ⟨hS.1, by rw [hv]; exact hS.2⟩
    exact ⟨p d, Finset.mem_image_of_mem p hd, x, y, hl d x y hxy, hx, hy⟩
  have hle := vertex_ncard_le_of_hits_cuts H _ hits
  have hcard := A.property.2.1.trans (congrArg Set.ncard hv)
  have hsize : (A.val.image p).card = A.val.card :=
    le_antisymm Finset.card_image_le (Nat.le_of_add_le_add_right (hcard.le.trans hle))
  refine ⟨⟨?_, by rw [hsize, hcard], hits⟩, Finset.card_image_iff.mp hsize⟩
  intro e he
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet (A.property.1 hd)
  exact (hl _ x y hxy).edge_mem

/-- Evaluate the exponent of the projected ordered pair at every ambient label,
including labels outside the actual edge set. -/
theorem project_pair {V E : Type*} [Finite V] [Finite E] (H : Graph V E) (a b : E)
    (ha : a ∈ H.edgeSet) (hb : b ∈ H.edgeSet) (_hab : a ≠ b)
    (A B : Tree (replace H a b)) (hd : Disjoint A.val B.val)
    (hu : (↑(A.val ∪ B.val) : Set E) = (replace H a b).edgeSet) :
    ∃ T : Fin (2 * 1) → Tree H, ∀ e : E,
      tupleExponent T e = (if e = b then (1 : ℤ) else 0) - (if e = a then (1 : ℤ) else 0) := by
  let p (d : E) := if d = b then a else d
  have proj := project_tree H (replace H a b) p rfl (fun _ _ _ h => h)
  let P (C : Tree (replace H a b)) : Tree H := ⟨C.val.image p, (proj C).1⟩
  let T : Fin 2 → Tree H := ![P A, P B]
  refine ⟨T, fun e => ?_⟩
  let f (d : E) := if e = d then (1 : ℤ) else 0
  have hp (C : Tree (replace H a b)) : treeVector (P C) e = ∑ d ∈ C.val, f (p d) := by
    have h := Finset.sum_ite_eq (C.val.image p) e (fun _ => (1 : ℤ))
    rw [Finset.sum_image (proj C).2] at h
    exact h.symm
  let s := A.val ∪ B.val
  have hs : (s : Set E) = H.edgeSet := hu.trans (replace_edgeSet H a b ha hb)
  have hbs : b ∈ s := (Set.ext_iff.mp hs b).mpr hb
  have hbase : ∑ d ∈ s, f d = edgeVector H e := by
    dsimp only [f, edgeVector]
    rw [Finset.sum_ite_eq, ← hs, Finset.mem_coe]
    split_ifs <;> rfl
  have hmove : (∑ d ∈ s.erase b, f (p d)) = ∑ d ∈ s.erase b, f d :=
    Finset.sum_congr rfl fun d hd => by rw [show p d = d from ite_eq_right (Finset.mem_erase.mp hd).1]
  rw [tupleExponent, one_smul, Pi.sub_apply, Fin.sum_univ_two, Pi.add_apply]
  change edgeVector H e - (treeVector (P A) e + treeVector (P B) e) = f b - f a
  rw [hp, hp, ← Finset.sum_union hd, ← Finset.sum_erase_add s (fun d => f (p d)) hbs,
    hmove, show p b = a from ite_eq_left rfl, Finset.sum_erase_eq_sub hbs, hbase]
  abel

end Martin.Saddle
