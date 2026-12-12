import Martin.Deletion.Basic
import Mathlib.Data.Set.Finite.Lemmas

/-!
# The unique assignment of a rooted tree

In a spanning tree, every crossing edge from an already reached set must
choose its outside endpoint. Enlarging the set and removing that edge proves
existence and uniqueness simultaneously. Conversely a missed cut has a shore
away from the root. Each chosen end there has an alternative on the same
shore. Rerouting along a finite cycle would give a second assignment.
-/

open ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Classical Graph

namespace Martin.Deletion

variable {V E U : Type*}

/-- Injective endpoint choices avoiding the vertices already reached. -/
private def Choice (H : Graph V E) (x : U → V) (S : Set V) {T : Finset E} (f : T → U) : Prop :=
  Function.Injective f ∧ ∀ e, H.Inc e.val (x (f e)) ∧ x (f e) ∉ S

/-- After crossing into a new vertex, the remaining edges have to avoid
that vertex as well. The cardinality balance and cut condition persist. -/
private theorem grow_unique [Finite V] (H : Graph V E) (x : U → V)
    (hi : Function.Injective x) (T : Finset E) (S : Set V)
    (hne : S.Nonempty) (hsub : S ⊆ V(H)) (hcover : V(H) \ S ⊆ Set.range x)
    (hsize : T.card + S.ncard = V(H).ncard)
    (hcut : ∀ A, S ⊆ A → IsShore H A → ∃ e ∈ T, e ∈ H.edgeCut A) :
    ∃! f : T → U, Choice H x S f := by
  induction T using Finset.eraseInduction generalizing S with
  | _ T ih =>
    rcases Set.eq_or_ssubset_of_subset hsub with heq | hs
    · rw [heq] at hsize
      have ht : T = ∅ := Finset.card_eq_zero.mp (by omega)
      have hempty (e : T) : False := by simpa [ht] using e.property
      refine ⟨fun e => (hempty e).elim, ⟨?_, ?_⟩, ?_⟩
      · exact fun e _ _ => (hempty e).elim
      · exact fun e => (hempty e).elim
      · exact fun _ _ => funext fun e => (hempty e).elim
    obtain ⟨e, he, a, b, hab, ha, hb⟩ := hcut S Set.Subset.rfl ⟨hne, hs⟩
    obtain ⟨u, rfl⟩ := hcover ⟨hab.right_mem, hb⟩
    have hrest : ∀ A, insert (x u) S ⊆ A → IsShore H A →
        ∃ d ∈ T.erase e, d ∈ H.edgeCut A := by
      intro A hA hshore
      have hSA : S ⊆ A := (Set.subset_insert _ S).trans hA
      obtain ⟨d, hd, hdA⟩ := hcut A hSA hshore
      refine ⟨d, Finset.mem_erase.mpr ⟨?_, hd⟩, hdA⟩
      rintro rfl
      rcases hab.mem_edgeCut_iff.mp hdA with h | h
      · exact h.2 (hA (Set.mem_insert _ _))
      · exact h.2 (hSA ha)
    have hcover' : V(H) \ insert (x u) S ⊆ Set.range x :=
      fun _ h => hcover ⟨h.1, fun ht => h.2 (Set.mem_insert_of_mem _ ht)⟩
    have hsize' : (T.erase e).card + (insert (x u) S).ncard = V(H).ncard := by
      rw [Set.ncard_insert_of_notMem hb, Nat.add_comm S.ncard, ← Nat.add_assoc,
        Finset.card_erase_add_one he, hsize]
    obtain ⟨g, hg, huniq⟩ := ih e he (insert (x u) S) (Set.insert_nonempty _ _)
      (Set.insert_subset hab.right_mem hsub) hcover' hsize' hrest
    have hgu (d : T.erase e) : g d ≠ u := by
      intro h
      exact (hg.2 d).2 (by rw [h]; exact Set.mem_insert _ _)
    let rest (d : T) (h : d.val ≠ e) : T.erase e := ⟨d.val, Finset.mem_erase.mpr ⟨h, d.property⟩⟩
    let f (d : T) := if h : d.val = e then u else g (rest d h)
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · intro d k h
      dsimp only [f] at h
      split_ifs at h with hd hk hk
      · exact Subtype.ext (hd.trans hk.symm)
      · exact (hgu (rest k hk) h.symm).elim
      · exact (hgu (rest d hd) h).elim
      · exact Subtype.ext (congrArg (fun t : T.erase e => t.val) (hg.1 h))
    · intro d
      dsimp only [f]
      split
      next hd => exact ⟨hd.symm ▸ hab.inc_right, hb⟩
      next hd =>
        have h := hg.2 (rest d hd)
        exact ⟨h.1, fun ht => h.2 (Set.mem_insert_of_mem _ ht)⟩
    · intro f' hf'
      have forced : f' ⟨e, he⟩ = u := by
        apply hi
        have h := hf'.2 ⟨e, he⟩
        exact h.1.eq_of_isLink_of_ne_left hab (fun h' => h.2 (h'.symm ▸ ha))
      let incl (d : T.erase e) : T := ⟨d.val, Finset.mem_of_mem_erase d.property⟩
      have hres : Choice H x (insert (x u) S) (f' ∘ incl) := by
        refine ⟨fun _ _ h => Subtype.ext (congrArg (fun t : T => t.val) (hf'.1 h)), ?_⟩
        intro d
        have h := hf'.2 (incl d)
        refine ⟨h.1, ?_⟩
        rintro (heq | hmem)
        · have hdu : f' (incl d) = u := hi heq
          have hd := hf'.1 (hdu.trans forced.symm)
          exact (Finset.mem_erase.mp d.property).1 (congrArg Subtype.val hd)
        · exact h.2 hmem
      have hre := huniq _ hres
      funext d
      dsimp only [f]
      split
      next hd => exact (congrArg f' (Subtype.ext hd : d = ⟨e, he⟩)).trans forced
      next hd => exact congrFun hre (rest d hd)

/-- An alternative successor at each point of a nonempty finite subset
provides a nonidentity permutation using allowed arrows only. A smallest
such subset equals the image of any choice of alternative successors. -/
private theorem reroute {A : Type*} [Finite A] (R : A → A → Prop) (hrefl : ∀ a, R a a)
    (S : Set A) (hne : S.Nonempty) (hstep : ∀ a ∈ S, ∃ b ∈ S, b ≠ a ∧ R a b) :
    ∃ σ : A → A, Function.Bijective σ ∧ (∀ a, R a (σ a)) ∧ ∃ a, σ a ≠ a := by
  let P : Set (Set A) := {B | B.Nonempty ∧ ∀ a ∈ B, ∃ b ∈ B, b ≠ a ∧ R a b}
  obtain ⟨B, ⟨hb, hs⟩, hmin⟩ := Set.exists_min_image P Set.ncard (Set.toFinite _) ⟨S, hne, hstep⟩
  choose t ht hne' hR using (fun a : B => hs a.val a.property)
  have hsub : Set.range t ⊆ B := by
    rintro _ ⟨a, rfl⟩
    exact ht a
  have heq : Set.range t = B := by
    refine Set.eq_of_subset_of_ncard_le hsub (hmin _ ⟨?_, ?_⟩)
    · obtain ⟨a, ha⟩ := hb
      exact ⟨_, Set.mem_range_self (f := t) ⟨a, ha⟩⟩
    · intro a ha
      let b : B := ⟨a, hsub ha⟩
      exact ⟨t b, Set.mem_range_self b, hne' b, hR b⟩
  let σ (a : A) := if h : a ∈ B then t ⟨a, h⟩ else a
  have hsur : Function.Surjective σ := by
    intro a
    by_cases ha : a ∈ B
    · obtain ⟨b, rfl⟩ := show a ∈ Set.range t from heq.symm ▸ ha
      exact ⟨b.val, dite_eq_left b.property⟩
    · exact ⟨a, dite_eq_right ha⟩
  refine ⟨σ, hsur.bijective_of_finite, ?_, ?_⟩
  · intro a
    dsimp only [σ]
    split
    next ha => exact hR ⟨a, ha⟩
    next => exact hrefl a
  · obtain ⟨a, ha⟩ := hb
    exact ⟨a, by rw [show σ a = t ⟨a, ha⟩ from dite_eq_left ha]; exact hne' ⟨a, ha⟩⟩

/-- If no chosen edge crosses a shore disjoint from the root, every chosen
end in that shore has a different available end there. -/
private theorem hit_away (H : Graph V E) (ρ : V) (x : U → V)
    (hx : Set.range x = V(H) \ {ρ}) (hl : ∀ e v, ¬ H.IsLink e v v) (T : Finset E)
    (f : T → U) (hf : Function.Bijective f) (hinc : ∀ e, H.Inc e.val (x (f e)))
    (hu : ∀ g : T → U, Function.Bijective g ∧ (∀ e, H.Inc e.val (x (g e))) → g = f)
    (S : Set V) (hne : S.Nonempty) (hsub : S ⊆ V(H)) (hρ : ρ ∉ S) :
    ∃ e ∈ T, e ∈ H.edgeCut S := by
  by_contra hmiss
  have cover (a : V) (ha : a ∈ S) : ∃ e : T, x (f e) = a := by
    have h : a ∈ Set.range x := hx.symm ▸
      (show a ∈ V(H) \ {ρ} from ⟨hsub ha, fun he => hρ ((Set.mem_singleton_iff.mp he) ▸ ha)⟩)
    obtain ⟨u, rfl⟩ := h
    obtain ⟨e, he⟩ := hf.2 u
    exact ⟨e, congrArg x he⟩
  let D : Set T := {e | x (f e) ∈ S}
  have hD : D.Nonempty := by
    obtain ⟨a, ha⟩ := hne
    obtain ⟨e, he⟩ := cover a ha
    exact ⟨e, show x (f e) ∈ S from he.symm ▸ ha⟩
  let R (e d : T) := H.Inc e.val (x (f d))
  have step (e : T) (he : e ∈ D) : ∃ d ∈ D, d ≠ e ∧ R e d := by
    obtain ⟨y, hy⟩ := hinc e
    have hyS : y ∈ S := by
      by_contra h
      exact hmiss ⟨e.val, e.property, _, y, hy, he, h⟩
    obtain ⟨d, rfl⟩ := cover y hyS
    refine ⟨d, hyS, ?_, hy.inc_right⟩
    rintro rfl
    exact hl _ _ hy
  obtain ⟨σ, hσ, hR, e, he⟩ := reroute R hinc D hD step
  exact he (hf.1 (congrFun (hu (f ∘ σ) ⟨hf.comp hσ, hR⟩) e))

/-- In a loopless multigraph, a subset of actual edges is an Atlas spanning tree
if and only if assigning an incident nonroot vertex to each edge bijectively
has exactly one solution. -/
theorem tree_iff_unique {V E U : Type*} [Finite V] [Finite E] [Finite U]
    (H : Graph V E) (ρ : V) (x : U → V) (hr : ρ ∈ H.vertexSet) (hi : Function.Injective x)
    (hx : Set.range x = H.vertexSet \ {ρ}) (hl : ∀ e v, ¬ H.IsLink e v v)
    (T : Finset E) (ht : (↑T : Set E) ⊆ H.edgeSet) :
    IsSpanningTree H T ↔ ∃! f : T → U, Function.Bijective f ∧ ∀ e, H.Inc e.val (x (f e)) := by
  have hv : Nat.card U + 1 = V(H).ncard := by
    rw [← Set.ncard_range_of_injective hi, hx, Set.ncard_sdiff_singleton_add_one hr]
  have hc : Nat.card T = T.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  constructor
  · rintro ⟨_, hsize, hcut⟩
    obtain ⟨f, hf, huniq⟩ := grow_unique H x hi T {ρ} (Set.singleton_nonempty _)
      (Set.singleton_subset_iff.mpr hr) hx.ge (by simpa using hsize) (fun A _ => hcut A)
    refine ⟨f, ⟨(Nat.bijective_iff_injective_and_card f).mpr ⟨hf.1, by omega⟩,
      fun e => (hf.2 e).1⟩, ?_⟩
    intro g hg
    apply huniq
    refine ⟨hg.1.1, fun e => ⟨hg.2 e, ?_⟩⟩
    have h : x (g e) ∈ V(H) \ {ρ} := hx ▸ Set.mem_range_self (g e)
    exact h.2
  · rintro ⟨f, ⟨hf, hinc⟩, hu⟩
    refine ⟨ht, ?_, ?_⟩
    · have := (Nat.bijective_iff_injective_and_card f).mp hf |>.2
      omega
    · intro S hs
      have hit := hit_away H ρ x hx hl T f hf hinc hu
      by_cases hρ : ρ ∈ S
      · obtain ⟨a, ha, haS⟩ := Set.exists_of_ssubset hs.2
        rw [← Graph.edgeCut_vertexSet_diff (G := H) (S := S)]
        exact hit (V(H) \ S) ⟨a, ha, haS⟩ Set.sdiff_subset (fun h => h.2 hρ)
      · exact hit S hs.1 hs.2.1 hρ

end Martin.Deletion
