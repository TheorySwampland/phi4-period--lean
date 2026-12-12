import Martin.Projection
import Mathlib.Data.Fintype.Perm

/-!
# Labelling the occurrences of each edge

In an ordered partition of the copied graph each copy belongs to exactly one slot,
and projection is injective within each slot. Thus on each actual edge the labels
give a bijection from its slots to `Fin r`. These bijections are independent even
when two projected trees coincide.
-/

noncomputable section
open ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Classical Graph

namespace Martin

variable {V E : Type*} [Finite V] [Finite E] {H : Graph V E} {r : ℕ}

namespace Label

/-- Assign one copy of each edge to each of its occurrences. -/
abbrev Assignment (T : Fin (2 * r) → Tree H) :=
  (e : H.edgeSet) → Occ T e.val ≃ Fin r

/-- A balanced tuple decorated with all the choices of copy labels. -/
abbrev Decorated (H : Graph V E) (r : ℕ) :=
  Σ T : {T : Fin (2 * r) → Tree H // Balanced T}, Assignment T.val

/-- Put the selected labelled edges in a single slot. -/
def expand (T : Fin (2 * r) → Tree H) (f : Assignment T) (i : Fin (2 * r)) :
    Finset (E × Fin r) :=
  (Set.toFinite {a : E × Fin r | ∃ (he : a.1 ∈ H.edgeSet) (hi : a.1 ∈ (T i).val),
    f ⟨a.1, he⟩ ⟨i, hi⟩ = a.2}).toFinset

theorem mem_expand (T : Fin (2 * r) → Tree H) (f : Assignment T) (i : Fin (2 * r))
    (e : E) (j : Fin r) :
    (e, j) ∈ expand T f i ↔ ∃ (he : e ∈ H.edgeSet) (hi : e ∈ (T i).val),
      f ⟨e, he⟩ ⟨i, hi⟩ = j :=
  Set.Finite.mem_toFinset _

theorem image_expand (T : Fin (2 * r) → Tree H) (f : Assignment T) (i : Fin (2 * r)) :
    (expand T f i).image Prod.fst = (T i).val := by
  ext e
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨e', j⟩, hm, rfl⟩
    obtain ⟨_, hi, _⟩ := (mem_expand ..).mp hm
    exact hi
  · intro hi
    have he : e ∈ H.edgeSet := (T i).property.1 hi
    exact ⟨(e, f ⟨e, he⟩ ⟨i, hi⟩), (mem_expand ..).mpr ⟨he, hi, rfl⟩, rfl⟩

theorem spanning_expand (T : Fin (2 * r) → Tree H) (f : Assignment T)
    (i : Fin (2 * r)) : IsSpanningTree (parallelCopies H r) (expand T f i) := by
  rw [spanning_parallel_iff, image_expand]
  refine ⟨(T i).property, ?_⟩
  rintro ⟨e, j⟩ hj ⟨d, k⟩ hk h
  change e = d at h
  subst d
  obtain ⟨he, hi, rfl⟩ := (mem_expand ..).mp hj
  obtain ⟨_, _, rfl⟩ := (mem_expand ..).mp hk
  rfl

/-- Independent edge assignments give an ordered tree partition. -/
def toOrdered (H : Graph V E) (r : ℕ) :
    Decorated H r → {U : Fin (2 * r) → Tree (parallelCopies H r) // Ordered (H := H) U}
  | ⟨⟨T, _⟩, f⟩ => ⟨fun i => ⟨expand T f i, spanning_expand T f i⟩, by
      intro e he j
      obtain ⟨i, rfl⟩ := (f ⟨e, he⟩).surjective j
      refine ⟨i.val, (mem_expand ..).mpr ⟨he, i.property, rfl⟩, ?_⟩
      intro k hk
      obtain ⟨_, hi, hj⟩ := (mem_expand ..).mp hk
      exact congrArg Subtype.val ((f ⟨e, he⟩).injective hj)⟩

/-- Projecting recovers each tree, then reading off the copy in each slot
recovers its assignment. -/
theorem injective_toOrdered (H : Graph V E) (r : ℕ) :
    Function.Injective (toOrdered H r) := by
  rintro ⟨⟨T, hT⟩, f⟩ ⟨⟨U, hU⟩, g⟩ h
  have heq : expand T f = expand U g :=
    congrArg (fun x i => (x.val i).val) h
  have hTU : T = U := by
    funext i
    apply Subtype.ext
    rw [← image_expand T f i, ← image_expand U g i, heq]
  subst U
  have hfg : f = g := by
    funext e
    apply Equiv.ext
    intro i
    have hi : (e.val, g e i) ∈ expand T f i.val := by
      rw [heq]
      exact (mem_expand ..).mpr ⟨e.property, i.property, rfl⟩
    obtain ⟨_, _, hj⟩ := (mem_expand ..).mp hi
    exact hj
  subst g
  rfl

/-- Projection within a tree gives unique labels, and coverage across trees
gives a unique slot for each label. This also proves balance of the projection. -/
theorem surjective_toOrdered (H : Graph V E) (r : ℕ) :
    Function.Surjective (toOrdered H r) := by
  rintro ⟨U, hU⟩
  have hproj (i : Fin (2 * r)) := (spanning_parallel_iff H r _).mp (U i).property
  let T : Fin (2 * r) → Tree H := fun i => ⟨_, (hproj i).1⟩
  have slot (e : E) (i : Fin (2 * r)) (j : Fin r) (h : (e, j) ∈ (U i).val) :
      e ∈ (T i).val := Finset.mem_image_of_mem Prod.fst h
  have hex (e : H.edgeSet) (i : Occ T e.val) : ∃ j : Fin r, (e.val, j) ∈ (U i.val).val := by
    obtain ⟨⟨x, j⟩, hj, hx⟩ := Finset.mem_image.mp i.property
    change x = e.val at hx
    subst x
    exact ⟨j, hj⟩
  let F (e : H.edgeSet) (i : Occ T e.val) := (hex e i).choose
  have hF (e : H.edgeSet) (i : Occ T e.val) (j : Fin r) :
      (e.val, j) ∈ (U i.val).val ↔ F e i = j := by
    constructor
    · intro h
      exact congrArg Prod.snd ((hproj i.val).2 (hex e i).choose_spec h rfl)
    · rintro rfl
      exact (hex e i).choose_spec
  have hf (e : H.edgeSet) : Function.Bijective (F e) := by
    apply (Function.bijective_iff_existsUnique _).mpr
    intro j
    obtain ⟨i, hi, hu⟩ := hU e.val e.property j
    refine ⟨⟨i, slot _ _ _ hi⟩, (hF ..).mp hi, ?_⟩
    intro i' h'
    exact Subtype.ext (hu _ ((hF ..).mpr h'))
  let f : Assignment T := fun e => Equiv.ofBijective (F e) (hf e)
  have hT : Balanced T := fun e he => Nat.card_eq_of_equiv_fin (f ⟨e, he⟩)
  refine ⟨⟨⟨T, hT⟩, f⟩, ?_⟩
  apply Subtype.ext
  funext i
  apply Subtype.ext
  change expand T f i = (U i).val
  ext ⟨e, j⟩
  rw [mem_expand]
  constructor
  · rintro ⟨he, hi, h⟩
    exact (hF ⟨e, he⟩ ⟨i, hi⟩ j).mpr h
  · intro h
    have hi := slot _ _ _ h
    have he : e ∈ H.edgeSet := (T i).property.1 hi
    exact ⟨he, hi, (hF ⟨e, he⟩ ⟨i, hi⟩ j).mp h⟩

/-- The labelling bijection also works when `r = 0`. -/
def equivOrdered (H : Graph V E) (r : ℕ) :
    Decorated H r ≃ {U : Fin (2 * r) → Tree (parallelCopies H r) // Ordered (H := H) U} :=
  Equiv.ofBijective (toOrdered H r) ⟨injective_toOrdered H r, surjective_toOrdered H r⟩

theorem card_assignment (T : Fin (2 * r) → Tree H) (hT : Balanced T) :
    Nat.card (Assignment T) = r.factorial ^ H.edgeSet.ncard := by
  let _ : Fintype H.edgeSet := Fintype.ofFinite _
  have hf (e : H.edgeSet) : Nat.card (Occ T e.val ≃ Fin r) = r.factorial := by
    let _ : Fintype (Occ T e.val) := Fintype.ofFinite _
    have hc : Fintype.card (Occ T e.val) = r :=
      Nat.card_eq_fintype_card.symm.trans (hT e.val e.property)
    rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivFinOfCardEq hc), hc]
  unfold Assignment
  rw [Nat.card_pi]
  simp only [hf, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

end Label

/-- For each balanced tuple, the `r` labels on each actual edge can be assigned
in exactly `r!` ways, independently across the edge set. -/
theorem orderedCount_eq_tupleCount (H : Graph V E) (r : ℕ) :
    orderedCount H r = (r.factorial ^ H.edgeSet.ncard) * tupleCount H r := by
  let _ : Fintype {T : Fin (2 * r) → Tree H // Balanced T} := Fintype.ofFinite _
  unfold orderedCount tupleCount
  rw [← Nat.card_congr (Label.equivOrdered H r)]
  unfold Label.Decorated
  rw [Nat.card_sigma]
  simp only [fun T : {T : Fin (2 * r) → Tree H // Balanced T} =>
    Label.card_assignment T.val T.property, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.mul_comm]

end Martin
