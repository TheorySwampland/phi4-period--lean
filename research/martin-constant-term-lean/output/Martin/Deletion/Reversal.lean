import Martin.Deletion.Forced

/-!
# Inclusion-exclusion under reversal

For a fixed orientation, require the colour assignments in a set F and
exclude each event in a finite family C. Excluding one more event K
subtracts precisely the assignments satisfying the requirements in F ∪ K.
Balanced sets are closed under union, even when their constraints conflict.
-/

noncomputable section
open scoped Classical

namespace Martin.Deletion

variable {A B W U I : Type*}

private def remaining (s : A → U) (j : W → A) (F : Set (W × I))
    (C : Finset (Set (W × I))) : Set (A → I) :=
  {c | Slots s c ∧ Forces j c F ∧ ∀ K ∈ C, ¬Forces j c K}

private theorem exclude_one [Finite A] [Finite I] (s : A → U) (j : W → A)
    (F K : Set (W × I)) (C : Finset (Set (W × I))) :
    (remaining s j F (insert K C)).ncard =
      (remaining s j F C).ncard - (remaining s j (F ∪ K) C).ncard := by
  have both (c : A → I) : Forces j c (F ∪ K) ↔ Forces j c F ∧ Forces j c K :=
    Set.forall_mem_union
  have h : remaining s j F (insert K C) =
      remaining s j F C \ remaining s j (F ∪ K) C := by
    ext c
    simp only [remaining, Set.mem_ofPred_eq, Set.mem_sdiff, Finset.forall_mem_insert, both]
    tauto
  rw [h, Set.ncard_sdiff]
  exact fun c hc => ⟨hc.1, ((both c).mp hc.2.1).1, hc.2.2⟩

private theorem remaining_eq [Finite A] [Finite B] [Finite I]
    (s : A → U) (t : B → U) (j : W → A) (l : W → B)
    (hcount : ∀ F : Set (W × I), EqualEnds (s ∘ j) (t ∘ l) F →
      Nat.card {c : A → I // Slots s c ∧ Forces j c F} =
      Nat.card {c : B → I // Slots t c ∧ Forces l c F})
    (C : Finset (Set (W × I))) (hC : ∀ K ∈ C, EqualEnds (s ∘ j) (t ∘ l) K)
    (F : Set (W × I)) (hF : EqualEnds (s ∘ j) (t ∘ l) F) :
    (remaining s j F C).ncard = (remaining t l F C).ncard := by
  induction C using Finset.induction_on generalizing F with
  | empty => simpa [remaining, Set.ncard_ofPred] using hcount F hF
  | insert K C _ ih =>
    obtain ⟨hK, hrest⟩ := (Finset.forall_mem_insert _ _ _).mp hC
    have hu : EqualEnds (s ∘ j) (t ∘ l) (F ∪ K) := by
      unfold EqualEnds at *
      rw [Set.image_union, Set.image_union, hF, hK]
    rw [exclude_one, exclude_one, ih hrest F hF, ih hrest (F ∪ K) hu]

private theorem ways_as_remaining (s : A → U) (j : W → A) (g : W → U)
    (C : Finset (Set (W × I))) (hC : ∀ F, F ∈ C ↔ EqualEnds (s ∘ j) g F ∧ F ≠ ∅) :
    ways I s j g = (remaining s j ∅ C).ncard := by
  have h : remaining s j ∅ C = {c : A → I | Slots s c ∧ Acyclic j (s ∘ j) g c} := by
    ext c
    constructor
    · rintro ⟨hs, _, hc⟩
      refine ⟨hs, fun F hf hforced => ?_⟩
      by_contra hne
      exact hc F ((hC F).mpr ⟨hf, hne⟩) hforced
    · rintro ⟨hs, hc⟩
      refine ⟨hs, by simp [Forces], fun F hf hforced => ?_⟩
      obtain ⟨he, hne⟩ := (hC F).mp hf
      exact hne (hc F he hforced)
  rw [h, Set.ncard_ofPred]
  rfl

/-- Equal counts for joint constraints on every balanced set imply equal
acyclic counts. The same nonempty events are excluded on both sides. -/
theorem ways_eq_of_forced (I : Type*) [Finite I] [Finite A] [Finite B] [Finite W]
    (s : A → U) (t : B → U) (j : W → A) (l : W → B)
    (hcount : ∀ F : Set (W × I), EqualEnds (s ∘ j) (t ∘ l) F →
      Nat.card {c : A → I // Slots s c ∧ Forces j c F} =
      Nat.card {c : B → I // Slots t c ∧ Forces l c F}) :
    ways I s j (t ∘ l) = ways I t l (s ∘ j) := by
  let C := (Set.toFinite {F : Set (W × I) | EqualEnds (s ∘ j) (t ∘ l) F ∧ F ≠ ∅}).toFinset
  have hC (F) : F ∈ C ↔ EqualEnds (s ∘ j) (t ∘ l) F ∧ F ≠ ∅ := Set.Finite.mem_toFinset _
  have hC' (F) : F ∈ C ↔ EqualEnds (t ∘ l) (s ∘ j) F ∧ F ≠ ∅ := by
    rw [hC]
    exact and_congr eq_comm Iff.rfl
  rw [ways_as_remaining s j _ C hC, ways_as_remaining t l _ C hC']
  exact remaining_eq s t j l hcount C (fun K hK => ((hC K).mp hK).1) ∅ (by simp [EqualEnds])

/-- Reversing the shared edges of a complementary pair preserves the
number of acyclic slot colourings. -/
theorem ways_eq (I : Type*) [Finite I] {A B W U : Type*}
    [Finite A] [Finite B] [Finite W] [Finite U]
    (s : A → U) (t : B → U) (j : W → A) (l : W → B)
    (hj : Function.Injective j) (hl : Function.Injective l)
    (hd : ∀ u, load s u + load t u = 2 * Nat.card I) :
    ways I s j (t ∘ l) = ways I t l (s ∘ j) :=
  ways_eq_of_forced I s t j l (forced_card s t j l hj hl hd)

end Martin.Deletion
