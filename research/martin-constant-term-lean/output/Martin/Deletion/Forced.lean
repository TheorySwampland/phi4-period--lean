import Martin.Deletion.Extend

/-!
# Reversing a set of prescribed colours

A feasible colouring identifies the prescribed edges with distinct slots.
Equality of the two slot images gives a permutation of the prescriptions
matching both vertex and colour. Extend that matching on edges, then transport
every feasible colouring by the same edge bijection.
-/

namespace Martin.Deletion

variable {A B W U I : Type*}

private theorem load_of_slots {s : A → U} {c : A → I} (hc : Slots s c) (u : U) :
    load s u = Nat.card I := by
  refine Nat.card_eq_of_bijective (fun a : {a : A // s a = u} => c a.val) ⟨?_, ?_⟩
  · intro a b h
    exact Subtype.ext (hc.1 (Prod.ext (a.property.trans b.property.symm) h))
  · intro i
    obtain ⟨a, ha⟩ := hc.2 (u, i)
    exact ⟨⟨a, congrArg Prod.fst ha⟩, congrArg Prod.snd ha⟩

/-- A feasible set of prescriptions has at most one colour on any edge. -/
private theorem prescription_injective {j : W → A} {c : A → I} {F : Set (W × I)}
    (h : Forces j c F) : Function.Injective (fun z : F => z.val.1) := by
  intro x y hxy
  apply Subtype.ext
  exact Prod.ext hxy ((h _ x.property).symm.trans <|
    (congrArg (c ∘ j) hxy).trans (h _ y.property))

private theorem match_slots [Finite W] [Finite I] {s t : W → U} {F : Set (W × I)}
    (hf : EqualEnds s t F)
    (hi : Function.Injective (fun z : F => (s z.val.1, z.val.2))) :
    ∃ p : F ≃ F, ∀ z : F, (t (p z).val.1, (p z).val.2) = (s z.val.1, z.val.2) := by
  have exists_match (z : F) : ∃ w : F, (t w.val.1, w.val.2) = (s z.val.1, z.val.2) := by
    have hz : (s z.val.1, z.val.2) ∈ (fun a => (t a.1, a.2)) '' F := by
      unfold EqualEnds at hf
      rw [← hf]
      exact ⟨z.val, z.property, rfl⟩
    obtain ⟨w, hw, heq⟩ := hz
    exact ⟨⟨w, hw⟩, heq⟩
  choose p hp using exists_match
  have hinj : Function.Injective p := by
    intro x y hxy
    apply hi
    exact (hp x).symm.trans <|
      (congrArg (fun w : F => (t w.val.1, w.val.2)) hxy).trans (hp y)
  exact ⟨Equiv.ofBijective p (hinj.bijective_of_nat_card_le le_rfl), hp⟩

variable [Finite A] [Finite B] [Finite W] [Finite U] [Finite I]

private theorem forced_le (s : A → U) (t : B → U) (j : W → A) (l : W → B)
    (hj : Function.Injective j) (hl : Function.Injective l)
    (hd : ∀ u, load s u + load t u = 2 * Nat.card I)
    (F : Set (W × I)) (hf : EqualEnds (s ∘ j) (t ∘ l) F) :
    Nat.card {c : A → I // Slots s c ∧ Forces j c F} ≤
      Nat.card {c : B → I // Slots t c ∧ Forces l c F} := by
  by_cases hne : Nonempty {c : A → I // Slots s c ∧ Forces j c F}
  · obtain ⟨⟨c, hc, hforce⟩⟩ := hne
    have hdeg (u : U) : load s u = load t u := by
      have := hd u
      have := load_of_slots hc u
      omega
    have hfst := prescription_injective hforce
    obtain ⟨p, hp⟩ := match_slots hf (by
      intro x y hxy
      apply hfst
      apply hj
      apply hc.1
      change (s (j x.val.1), c (j x.val.1)) = (s (j y.val.1), c (j y.val.1))
      rw [hforce _ x.property, hforce _ y.property]
      exact hxy)
    let i (z : F) := j z.val.1
    let k (z : F) := l (p z).val.1
    have hi : Function.Injective i := hj.comp hfst
    have hk : Function.Injective k := hl.comp (hfst.comp p.injective)
    have hmatch (z : F) : t (k z) = s (i z) := congrArg Prod.fst (hp z)
    have heq : t ∘ k = s ∘ i := funext hmatch
    obtain ⟨e, he, hfree⟩ := extend s t i k hi hk hdeg (by rw [heq]; exact fun _ => rfl)
    have hvertex (b : B) : t b = s (e.symm b) := by
      obtain ⟨a, rfl⟩ := e.surjective b
      rw [Equiv.symm_apply_apply]
      by_cases ha : a ∈ Set.range i
      · obtain ⟨z, rfl⟩ := ha
        rw [he, hmatch]
      · exact hfree a ha
    have transport (d : A → I) (h : Slots s d ∧ Forces j d F) :
        Slots t (d ∘ e.symm) ∧ Forces l (d ∘ e.symm) F := by
      constructor
      · unfold Slots
        have eq : (fun b => (t b, (d ∘ e.symm) b)) =
            (fun a => (s a, d a)) ∘ e.symm := by
          funext b
          exact Prod.ext (hvertex b) rfl
        rw [eq]
        exact Function.Bijective.comp h.1 e.symm.bijective
      · intro z hz
        obtain ⟨w, hw⟩ := p.surjective ⟨z, hz⟩
        have hz' : e (i w) = l z.1 :=
          (he w).trans (congrArg (fun v : F => l v.val.1) hw)
        rw [Function.comp_apply, ← hz', Equiv.symm_apply_apply]
        exact (h.2 _ w.property).trans ((congrArg Prod.snd (hp w)).symm.trans
          (congrArg (fun v : F => v.val.2) hw))
    refine Nat.card_le_card_of_injective (fun d => ⟨d.val ∘ e.symm, transport _ d.property⟩) ?_
    intro d d' h
    apply Subtype.ext
    funext a
    have h' := congrFun (congrArg Subtype.val h) (e a)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h'
  · rw [Nat.card_eq_zero.mpr (Or.inl (not_nonempty_iff.mp hne))]
    exact Nat.zero_le _

/-- Balanced prescriptions preserve the number of colourings under reversal.
Complementary loads suffice, even if neither direction has a feasible colouring. -/
theorem forced_card (s : A → U) (t : B → U) (j : W → A) (l : W → B)
    (hj : Function.Injective j) (hl : Function.Injective l)
    (hd : ∀ u, load s u + load t u = 2 * Nat.card I)
    (F : Set (W × I)) (hf : EqualEnds (s ∘ j) (t ∘ l) F) :
    Nat.card {c : A → I // Slots s c ∧ Forces j c F} =
      Nat.card {c : B → I // Slots t c ∧ Forces l c F} :=
  le_antisymm (forced_le s t j l hj hl hd F hf)
    (forced_le t s l j hl hj (fun u => (Nat.add_comm ..).trans (hd u)) F (Eq.symm hf))

end Martin.Deletion
