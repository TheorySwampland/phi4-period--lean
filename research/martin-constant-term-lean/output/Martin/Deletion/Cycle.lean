import Martin.Deletion.Basic

/-!
# Acyclicity and uniqueness of the initial ends

Two bijections to the same set of slots agree on the complement of their
disagreement set. Hence on the disagreement set they reach the same slots,
giving a balanced constraint on the internal edges. Conversely, reversing
such a constraint preserves surjectivity, hence bijectivity by finiteness.
-/

open scoped Classical

namespace Martin.Deletion

variable {V E U I W Ω : Type*} {H : Graph V E} {ρ : V} {x : U → V}
    {j : W → H.edgeSet} {S : Ω → H.edgeSet → U} {opp : Ω → W → U}

/-- Any change of initial ends preserving the slots gives a forbidden constraint. -/
private theorem Side.unique_of_acyclic (hs : Side H ρ x j S opp) (d : Ω)
    (c : H.edgeSet → I) (hc : Slots (S d) c)
    (ha : Acyclic j (S d ∘ j) (opp d) c) (s : H.edgeSet → U)
    (hst : Start H x s) (hsc : Slots s c) : S d = s := by
  let F := {z : W × I | S d (j z.1) ≠ s (j z.1) ∧ c (j z.1) = z.2}
  let D := (fun z : W × I => j z.1) '' F
  have diff (e : H.edgeSet) (h : S d e ≠ s e) : e ∈ D := by
    obtain ⟨w, rfl, _⟩ := ((hs.ends d e (s e)).mp (hst e)).resolve_left h.symm
    exact ⟨(w, c (j w)), ⟨h, rfl⟩, rfl⟩
  have hop (z : W × I) (hz : z ∈ F) : s (j z.1) = opp d z.1 := by
    obtain ⟨w, hw, h⟩ :=
      ((hs.ends d (j z.1) _).mp (hst (j z.1))).resolve_left hz.1.symm
    exact h.trans (congrArg (opp d) (hs.embed hw))
  have heq : EqualEnds (S d ∘ j) (opp d) F := by
    unfold EqualEnds
    calc
      _ = (fun e => (S d e, c e)) '' D := by
        unfold D
        rw [Set.image_image]
        exact Set.image_congr fun z hz => Prod.ext rfl hz.2.symm
      _ = (fun e => (s e, c e)) '' D := by
        apply compl_injective
        rw [← Set.image_compl_eq hc, ← Set.image_compl_eq hsc]
        apply Set.image_congr
        intro e he
        exact Prod.ext (by_contra fun h => he (diff e h)) rfl
      _ = _ := by
        unfold D
        rw [Set.image_image]
        exact Set.image_congr fun z hz => Prod.ext (hop z hz) hz.2
  have hF : F = ∅ := ha F heq (fun _ hz => hz.2)
  funext e
  by_contra h
  obtain ⟨z, hz, _⟩ := diff e h
  exact Set.eq_empty_iff_forall_notMem.mp hF z hz

/-- Reverse exactly the marked internal edges. Equality of the two sets of slots
ensures that each slot formerly reached by a marked edge is still filled. -/
private theorem Side.acyclic_of_unique [Finite E] (hs : Side H ρ x j S opp) (d : Ω)
    (c : H.edgeSet → I) (hc : Slots (S d) c)
    (hu : ∀ s, Start H x s → Slots s c → S d = s) :
    Acyclic j (S d ∘ j) (opp d) c := by
  intro F heq hforce
  let marked (e : H.edgeSet) := ∃ z ∈ F, j z.1 = e
  let rev (e : H.edgeSet) := if h : marked e then opp d h.choose.1 else S d e
  have flip (z : W × I) (hz : z ∈ F) : rev (j z.1) = opp d z.1 := by
    have h : marked (j z.1) := ⟨z, hz, rfl⟩
    unfold rev
    rw [dite_eq_left h]
    exact congrArg (opp d) (hs.embed h.choose_spec.2)
  have hstart : Start H x rev := by
    intro e
    apply (hs.ends d e _).mpr
    by_cases h : marked e
    · exact Or.inr ⟨h.choose.1, h.choose_spec.2, dite_eq_left h⟩
    · exact Or.inl (dite_eq_right h)
  have hslots : Slots rev c := by
    apply (Nat.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_, Nat.card_eq_of_bijective _ hc⟩
    intro p
    obtain ⟨e, rfl⟩ := hc.2 p
    by_cases h : marked e
    · obtain ⟨z, hz, rfl⟩ := h
      have hin : (S d (j z.1), z.2) ∈ (fun y : W × I => ((S d ∘ j) y.1, y.2)) '' F :=
        ⟨z, hz, rfl⟩
      unfold EqualEnds at heq
      rw [heq] at hin
      obtain ⟨y, hy, hpair⟩ := hin
      refine ⟨j y.1, ?_⟩
      exact (Prod.ext (flip y hy) (hforce y hy)).trans
        (hpair.trans (Prod.ext rfl (hforce z hz).symm))
    · exact ⟨e, Prod.ext (dite_eq_right h) rfl⟩
  have h := hu rev hstart hslots
  exact Set.eq_empty_iff_forall_notMem.mpr fun z hz =>
    hs.distinct d z.1 ((congrFun h (j z.1)).trans (flip z hz))

/-- With the colours fixed and all slots filled, acyclicity says precisely that
the initial end of every edge is determined. -/
theorem Side.acyclic_iff_unique [Finite E] [Finite U] [Finite I] [Finite W]
    (hs : Side H ρ x j S opp) (d : Ω) (c : H.edgeSet → I) (hc : Slots (S d) c) :
    Acyclic j (S d ∘ j) (opp d) c ↔ ∀ s, Start H x s → Slots s c → S d = s :=
  ⟨hs.unique_of_acyclic d c hc, hs.acyclic_of_unique d c hc⟩

end Martin.Deletion
