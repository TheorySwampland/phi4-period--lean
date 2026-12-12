import Martin.Deletion.Tree

/-!
# Ordered tree assignments and colour classes

The colour of each actual edge records its unique slot in the ordered tree
assignment. Once an edge colouring is fixed, choosing an initial end for
every edge is the same as choosing such a function on each colour class.
Bijectivity onto vertex-colour slots then holds exactly when the functions
on the individual classes are bijections onto the nonroot vertices.
-/

noncomputable section

open ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Classical

namespace Martin.Deletion

variable {V E U I : Type*}

section Assignment

variable [Finite V] [Finite E] {H : Graph V E} {n : ℕ}

private def classes (c : {c : H.edgeSet → Fin n // Valid H c}) : TreeAssignment H n := by
  refine ⟨fun i => ⟨block H c.val i, c.property i⟩, ?_⟩
  intro e he
  refine ⟨c.val ⟨e, he⟩, (mem_block H c.val _ e).mpr ⟨he, rfl⟩, ?_⟩
  intro j hj
  obtain ⟨_, heq⟩ := (mem_block H c.val j e).mp hj
  exact heq.symm

/-- Recording the unique tree of each edge loses no information. -/
def colorEquiv (H : Graph V E) (n : ℕ) :
    {c : H.edgeSet → Fin n // Valid H c} ≃ TreeAssignment H n := by
  refine Equiv.ofBijective classes ⟨?_, ?_⟩
  · intro c d h
    apply Subtype.ext
    funext e
    have he : e.val ∈ ((classes c).val (c.val e)).val :=
      (mem_block H c.val _ _).mpr ⟨e.property, rfl⟩
    rw [h] at he
    obtain ⟨_, heq⟩ := (mem_block H d.val (c.val e) e.val).mp he
    exact heq.symm
  · intro T
    have h : ∀ e : H.edgeSet, ∃! i, e.val ∈ (T.val i).val :=
      fun e => T.property _ e.property
    obtain ⟨c, hc⟩ := forall_existsUnique_iff.mp h
    have hb (i : Fin n) : block H c i = (T.val i).val := by
      ext e
      rw [mem_block]
      constructor
      · rintro ⟨he, hi⟩
        exact (hc (a := ⟨e, he⟩) (b := i)).mpr hi
      · intro he
        have he' := (T.val i).property.1 he
        exact ⟨he', (hc (a := ⟨e, he'⟩) (b := i)).mp he⟩
    have hv : Valid H c := by
      intro i
      rw [hb]
      exact (T.val i).property
    exact ⟨⟨c, hv⟩, Subtype.ext (funext fun i => Subtype.ext (hb i))⟩

theorem card_valid (H : Graph V E) (n : ℕ) :
    Nat.card (TreeAssignment H n) = Nat.card {c : H.edgeSet → Fin n // Valid H c} :=
  Nat.card_congr (colorEquiv H n).symm

end Assignment

section Restriction

variable [Finite E] (H : Graph V E) (c : H.edgeSet → I)

private theorem block_subset (i : I) : (↑(block H c i) : Set E) ⊆ H.edgeSet := by
  intro e he
  exact ((mem_block H c i e).mp he).choose

private def edgeOf (i : I) (e : block H c i) : H.edgeSet :=
  ⟨e.val, block_subset H c i e.property⟩

private theorem color_edgeOf (i : I) (e : block H c i) :
    c (edgeOf H c i e) = i :=
  ((mem_block H c i e.val).mp e.property).choose_spec

private def splitByColor : (H.edgeSet → U) ≃ ((i : I) → (block H c i → U)) where
  toFun s i e := s (edgeOf H c i e)
  invFun f e := f (c e) ⟨e.val, (mem_block H c _ _).mpr ⟨e.property, rfl⟩⟩
  left_inv _ := rfl
  right_inv f := by
    funext i e
    obtain ⟨a, ha⟩ := e
    obtain ⟨_, rfl⟩ := (mem_block H c i a).mp ha
    rfl

private theorem slots_iff (s : H.edgeSet → U) :
    Slots s c ↔ ∀ i, Function.Bijective (splitByColor H c s i) := by
  constructor
  · intro h i
    constructor
    · intro a b hab
      have he : edgeOf H c i a = edgeOf H c i b := h.injective
        (Prod.ext hab ((color_edgeOf H c i a).trans (color_edgeOf H c i b).symm))
      exact Subtype.ext (congrArg (fun z : H.edgeSet => z.val) he)
    · intro u
      obtain ⟨e, he⟩ := h.surjective (u, i)
      have hi : c e = i := congrArg Prod.snd he
      exact ⟨⟨e.val, (mem_block H c i _).mpr ⟨e.property, hi⟩⟩, congrArg Prod.fst he⟩
  · intro h
    constructor
    · intro a b hab
      have hi : c a = c b := congrArg Prod.snd hab
      let a' : block H c (c a) := ⟨a.val, (mem_block H c _ _).mpr ⟨a.property, rfl⟩⟩
      let b' : block H c (c a) := ⟨b.val, (mem_block H c _ _).mpr ⟨b.property, hi.symm⟩⟩
      have he : a' = b' := (h (c a)).injective (show s a = s b from congrArg Prod.fst hab)
      exact Subtype.ext (congrArg (fun z : block H c (c a) => z.val) he)
    · rintro ⟨u, i⟩
      obtain ⟨e, he⟩ := (h i).surjective u
      exact ⟨edgeOf H c i e, Prod.ext he (color_edgeOf H c i e)⟩

private theorem unique_family_iff {α : I → Type*} (p : (i : I) → α i → Prop) :
    (∃! f : ∀ i, α i, ∀ i, p i (f i)) ↔ ∀ i, ∃! a, p i a := by
  constructor
  · rintro ⟨g, hg, hu⟩ i
    refine ⟨g i, hg i, fun a ha => ?_⟩
    have h : ∀ j, p j (Function.update g i a j) := by
      intro j
      by_cases hji : j = i
      · subst j
        rwa [Function.update_self]
      · rw [Function.update_of_ne hji]
        exact hg j
    simpa only [Function.update_self] using congrFun (hu _ h) i
  · intro h
    choose f hf using fun i => (h i).exists
    exact ⟨f, hf, fun g hg => funext fun i => (h i).unique (hg i) (hf i)⟩

/-- The global uniqueness test decomposes over the colour classes, even
when the set of colours is empty or infinite. -/
theorem unique_start_iff_blockwise (x : U → V) :
    (∃! s : H.edgeSet → U, Start H x s ∧ Slots s c) ↔
    ∀ i, ∃! f : block H c i → U, Function.Bijective f ∧
      ∀ e, H.Inc e.val (x (f e)) := by
  rw [← unique_family_iff (α := fun i => block H c i → U)
    (fun i f => Function.Bijective f ∧ ∀ e, H.Inc e.val (x (f e)))]
  apply (splitByColor (U := U) H c).existsUnique_congr
  intro s
  rw [slots_iff H c s]
  constructor
  · rintro ⟨hs, hb⟩ i
    exact ⟨hb i, fun e => hs (edgeOf H c i e)⟩
  · intro h
    refine ⟨fun e => ?_, fun i => (h i).1⟩
    exact (h (c e)).2 ⟨e.val, (mem_block H c _ _).mpr ⟨e.property, rfl⟩⟩

end Restriction

/-- A colouring is a tree partition exactly when there is a unique choice
of incident nonroot ends filling every vertex-colour slot. -/
theorem valid_iff_unique [Finite V] [Finite E] [Finite U]
    (H : Graph V E) (ρ : V) (x : U → V) (hr : ρ ∈ H.vertexSet)
    (hi : Function.Injective x) (hx : Set.range x = H.vertexSet \ {ρ})
    (hl : ∀ e v, ¬ H.IsLink e v v) (c : H.edgeSet → I) :
    Valid H c ↔ ∃! s : H.edgeSet → U, Start H x s ∧ Slots s c := by
  rw [unique_start_iff_blockwise H c x, Valid]
  exact forall_congr' fun i => tree_iff_unique H ρ x hr hi hx hl _ (block_subset H c i)

end Martin.Deletion
