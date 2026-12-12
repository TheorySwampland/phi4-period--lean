import Martin.Progression
import Martin.Growth
import Mathlib.Order.Filter.AtTopBot.ModEq

/-!
# Recovering Martin sequences from one arithmetic progression

For the size comparison only unbounded coincidence is used. To recover all
moments we require coincidence on the tail of a fixed residue class. Here the
complementary-tree bound guarantees a nonzero value on that class.
-/

open Filter ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Classical

namespace Martin

/-- Equality on a progression forces equal nonnegative signatures as soon as
one value of the common restriction is nonzero. -/
theorem SplitsFrom.signatures_eq_of_progression {N : ℕ} {f g c d : ℕ → ℚ}
    (hf : SplitsFrom N f c) (hg : SplitsFrom N g d)
    (hc : ∀ m, 0 ≤ c m) (hd : ∀ m, 0 ≤ d m)
    (q a : ℕ) (hq : 0 < q)
    (h : ∀ n, N ≤ n → n ≡ a [MOD q] → f n = g n)
    (hne : ∃ n, N ≤ n ∧ n ≡ a [MOD q] ∧ f n ≠ 0) : c = d := by
  let F (i : Bool) := if i then f else fun n => g n * (-1)
  let C (i : Bool) := if i then c else d
  have hs : ∀ i ∈ Finset.univ, SplitsFrom N (F i) (C i) := by
    intro i _
    cases i
    · exact hg.mul_const (-1)
    · exact hf
  have hnn : ∀ i ∈ Finset.univ, ∀ m, 0 ≤ C i m := by
    intro i _
    cases i
    · exact hd
    · exact hc
  have hz : ∀ n, N ≤ n → n ≡ a [MOD q] → ∑ i : Bool, F i n = 0 := by
    intro n hn ha
    rw [Fintype.sum_bool]
    simp [F, h n hn ha]
  obtain ⟨n, hn, ha, hfn⟩ := hne
  by_contra hcd
  have hsep := SplitsFrom.group_progression Finset.univ F C q a hq hs hnn hz c n hn ha
  rw [Finset.sum_filter, Fintype.sum_bool] at hsep
  exact hfn (by simpa [F, C, Ne.symm hcd] using hsep)

/-- Agreement of positive Laurent moment sequences on a tail of any one
residue class determines their entire sequences, starting at zero. -/
theorem moments_eq_of_progression {σ τ : Type*} (f : Laurent σ) (g : Laurent τ)
    (hf : ∀ m, 0 < moments f m) (hg : ∀ m, 0 < moments g m)
    (q a : ℕ) (hq : 0 < q)
    (h : ∀ᶠ n : ℕ in atTop, n ≡ a [MOD q] → moments f n = moments g n) :
    moments f = moments g := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  obtain ⟨n, ha, hn⟩ := ((Nat.frequently_modEq hq.ne' a).and_eventually
    (eventually_ge_atTop N)).exists
  exact SplitsFrom.signatures_eq_of_progression (moments_split f N) (moments_split g N)
    (fun m => (hf m).le) (fun m => (hg m).le) q a hq hN ⟨n, hn, ha, (hf n).ne'⟩

/-- A tail of a single arithmetic progression of unordered Martin counts
suffices for the two primitive completions, with independent deletion vertices. -/
theorem martin_progression {V₁ E₁ V₂ E₂ : Type*} [Finite V₁] [Finite E₁] [Finite V₂] [Finite E₂]
    (G : Graph V₁ E₁) (hG : IsPrimitiveCompletion G) (v : G.vertexSet)
    (K : Graph V₂ E₂) (hK : IsPrimitiveCompletion K) (w : K.vertexSet)
    (q a : ℕ) (hq : 0 < q)
    (h : ∀ᶠ n : ℕ in atTop, n ≡ a [MOD q] →
      martinTerm (G.deleteVerts {v.val}) n = martinTerm (K.deleteVerts {w.val}) n) :
    G.vertexSet.ncard = K.vertexSet.ncard ∧
      moments (phi (G.deleteVerts {v.val})) = moments (phi (K.deleteVerts {w.val})) ∧
      ∀ r : ℕ, martinTerm (G.deleteVerts {v.val}) r = martinTerm (K.deleteVerts {w.val}) r := by
  have hv := vertex_eq_of_infinite_martinTerm_eq G hG v K hK w
    (Nat.frequently_atTop_iff_infinite.mp ((Nat.frequently_modEq hq.ne' a).mp h))
  have he : (G.deleteVerts {v.val}).edgeSet.ncard = (K.deleteVerts {w.val}).edgeSet.ncard := by
    rw [edge_deletion G hG v, edge_deletion K hK w, hv]
  have bridge := martinTerm_eq_iff_moments_eq _ _ (deletion_two_le G hG v)
    (deletion_two_le K hK w) he
  have hm := moments_eq_of_progression _ _ (moments_pos_deletion G hG v)
    (moments_pos_deletion K hK w) q a hq (h.mono fun n hn ha => (bridge n).mp (hn ha))
  exact ⟨hv, hm, fun r => (bridge r).mpr (congrFun hm r)⟩

end Martin
