import Martin.Deletion.Cycle

/-! Counting unique initial-end assignments by the common orientation parameter. -/

noncomputable section

namespace Martin.Deletion

variable {V E U W Ω : Type*} [Finite E] [Finite U] [Finite W] [Fintype Ω]
    {H : Graph V E} {ρ : V} {x : U → V} {j : W → H.edgeSet}
    {S : Ω → H.edgeSet → U} {opp : Ω → W → U}

theorem Side.sum_ways (hs : Side H ρ x j S opp) (I : Type*) [Finite I] :
    Nat.card {c : H.edgeSet → I // ∃! s, Start H x s ∧ Slots s c} =
      ∑ d : Ω, ways I (S d) j (opp d) := by
  let T (d : Ω) := {c : H.edgeSet → I // Slots (S d) c ∧ Acyclic j (S d ∘ j) (opp d) c}
  have hstart (d : Ω) : Start H x (S d) :=
    fun e => (hs.ends d e _).mpr (.inl rfl)
  let f : (Σ d, T d) → {c : H.edgeSet → I // ∃! s, Start H x s ∧ Slots s c} :=
    fun ⟨d, c⟩ => ⟨c.val, S d, ⟨hstart d, c.property.1⟩,
      fun _ h => ((hs.acyclic_iff_unique _ _ c.property.1).mp c.property.2 _ h.1 h.2).symm⟩
  have inj : Function.Injective f := by
    rintro ⟨d, c⟩ ⟨d', c'⟩ h
    have hc : c.val = c'.val := congrArg Subtype.val h
    have he : S d = S d' := (hs.acyclic_iff_unique d c.val c.property.1).mp c.property.2
      _ (hstart d') (hc.symm ▸ c'.property.1)
    have : d' = d := (hs.complete _ (hstart d)).unique he.symm rfl
    subst d'
    rw [show c = c' from Subtype.ext hc]
  have surj : Function.Surjective f := by
    rintro ⟨c, s, ⟨hs', hc⟩, hu⟩
    obtain ⟨d, rfl, _⟩ := hs.complete _ hs'
    have ha := (hs.acyclic_iff_unique d c hc).mpr fun t ht htc => (hu t ⟨ht, htc⟩).symm
    exact ⟨⟨d, c, hc, ha⟩, rfl⟩
  rw [← Nat.card_eq_of_bijective _ (show Function.Bijective f from ⟨inj, surj⟩), Nat.card_sigma]
  rfl

end Martin.Deletion
