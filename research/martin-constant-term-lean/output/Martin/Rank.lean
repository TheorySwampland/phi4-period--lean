import Martin.Tuple
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank from vertex potentials

An edge identifies its two endpoint values. The codimension of the remaining
space of potentials is submodular on edge sets. At rank |V| − 1 the only
potentials are constants, so a nontrivial shore cannot miss every chosen edge.
This gives the cut condition in the Atlas spanning-tree definition directly.
-/

noncomputable section

open ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Graph

namespace Martin

variable {V E : Type*} (H : Graph V E)

/-- Vertex functions constant along every selected edge. -/
def potential (s : Finset E) : Submodule ℚ (H.vertexSet → ℚ) where
  carrier := {f | ∀ e ∈ s, ∀ x y : H.vertexSet, H.IsLink e x.val y.val → f x = f y}
  zero_mem' := fun _ _ _ _ _ => rfl
  add_mem' := by
    intro f g hf hg e he x y hxy
    exact congrArg₂ (· + ·) (hf e he x y hxy) (hg e he x y hxy)
  smul_mem' := by
    intro c f hf e he x y hxy
    exact congrArg (c • ·) (hf e he x y hxy)

/-- Codimension of the potential space for a graph with finitely many vertices. -/
def edgeRank (s : Finset E) : ℕ :=
  H.vertexSet.ncard - Module.finrank ℚ (potential H s)

theorem potential_antitone : Antitone (potential H) := by
  intro a b h f hf e he
  exact hf e (h he)

theorem potential_union [DecidableEq E] (a b : Finset E) :
    potential H (a ∪ b) = potential H a ⊓ potential H b := by
  refine le_antisymm (le_inf (potential_antitone H Finset.subset_union_left)
    (potential_antitone H Finset.subset_union_right)) ?_
  intro f hf e he
  rcases Finset.mem_union.mp he with h | h
  · exact hf.1 e h
  · exact hf.2 e h

variable [Finite V]

theorem finrank_potential_le (s : Finset E) :
    Module.finrank ℚ (potential H s) ≤ H.vertexSet.ncard := by
  let := Fintype.ofFinite H.vertexSet
  simpa only [Module.finrank_pi, Set.fintypeCard_eq_ncard] using (potential H s).finrank_le

theorem edgeRank_mono : Monotone (edgeRank H) := by
  intro a b hab
  exact Nat.sub_le_sub_left (Submodule.finrank_mono (potential_antitone H hab)) _

theorem edgeRank_submodular [DecidableEq E] (a b : Finset E) :
    edgeRank H (a ∪ b) + edgeRank H (a ∩ b) ≤ edgeRank H a + edgeRank H b := by
  have hs : potential H a ⊔ potential H b ≤ potential H (a ∩ b) :=
    sup_le (potential_antitone H Finset.inter_subset_left)
      (potential_antitone H Finset.inter_subset_right)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (potential H a) (potential H b)
  have hle := Submodule.finrank_mono hs
  have hi := finrank_potential_le H (a ∩ b)
  have hu := finrank_potential_le H (a ∪ b)
  unfold edgeRank
  rw [potential_union] at hu ⊢
  omega

private def unitPotential (s : Finset E) : potential H s :=
  ⟨fun _ => 1, fun _ _ _ _ _ => rfl⟩

omit [Finite V] in
private theorem unitPotential_ne (s : Finset E) (hV : H.vertexSet.Nonempty) :
    unitPotential H s ≠ 0 := by
  obtain ⟨x, hx⟩ := hV
  intro heq
  exact one_ne_zero (congrArg (fun f : potential H s => f.val ⟨x, hx⟩) heq : (1 : ℚ) = 0)

theorem edgeRank_le (hV : H.vertexSet.Nonempty) (s : Finset E) :
    edgeRank H s ≤ H.vertexSet.ncard - 1 :=
  Nat.sub_le_sub_left
    (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨unitPotential H s, unitPotential_ne H s hV⟩) _

/-- A missing cut produces a nonconstant potential. At full rank, all potentials
are multiples of the unit potential. -/
theorem hits_cuts_of_full_rank (s : Finset E) (hr : edgeRank H s + 1 = H.vertexSet.ncard)
    (S : Set V) (hS : IsShore H S) : ∃ e ∈ s, e ∈ H.edgeCut S := by
  classical
  by_contra hmiss
  obtain ⟨x, hx⟩ := hS.1
  obtain ⟨y, hy, hyn⟩ := Set.exists_of_ssubset hS.2
  let f : H.vertexSet → ℚ := fun v => if v.val ∈ S then 1 else 0
  have hf : f ∈ potential H s := by
    intro e he u v huv
    have huv' : u.val ∈ S ↔ v.val ∈ S := by
      constructor
      · intro hu
        by_contra hv
        exact hmiss ⟨e, he, u.val, v.val, huv, hu, hv⟩
      · intro hv
        by_contra hu
        exact hmiss ⟨e, he, v.val, u.val, huv.symm, hv, hu⟩
    simp only [f, huv']
  have hdim : Module.finrank ℚ (potential H s) = 1 := by
    have := finrank_potential_le H s
    unfold edgeRank at hr
    omega
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ (unitPotential_ne H s ⟨y, hy⟩)).mp
    hdim ⟨f, hf⟩
  have hc' (v : H.vertexSet) : c * 1 = f v :=
    congrArg (fun g : potential H s => g.val v) hc
  have hxy := (hc' ⟨x, hS.2.1 hx⟩).symm.trans (hc' ⟨y, hy⟩)
  simp [f, hx, hyn] at hxy

end Martin
