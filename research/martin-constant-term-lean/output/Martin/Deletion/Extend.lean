import Martin.Deletion.Basic

/-!
# Extending a prescribed matching

A prescribed matching can change the label of individual elements. If it uses
each label equally often on both sides, it leaves equally large residual fibres.
Match these fibres separately, retaining the prescribed pairs.
-/

noncomputable section
open scoped Classical

namespace Martin.Deletion

variable {A B T U : Type*}

/-- Separate the prescribed part of a matching from its complement. -/
private def splitRange (i : T → A) (hi : Function.Injective i) :
    T ⊕ {a // a ∉ Set.range i} ≃ A :=
  (Equiv.sumCongr (Equiv.ofInjective i hi) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range i))

private theorem load_split [Finite A] [Finite T] (s : A → U) (i : T → A)
    (hi : Function.Injective i) (u : U) :
    load s u = load (s ∘ i) u + load (fun a : {a // a ∉ Set.range i} => s a.val) u := by
  let e := (splitRange i hi).subtypeEquivOfSubtype (p := fun a => s a = u)
  unfold load
  rw [Nat.card_congr (e.symm.trans Equiv.subtypeSum), Nat.card_sum]
  rfl

/-- Extend the bijection between two embedded copies of `T` so the remaining
elements match label by label. -/
theorem extend [Finite A] [Finite B] [Finite T] [Finite U]
    (s : A → U) (t : B → U) (i : T → A) (j : T → B)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (h : ∀ u, load s u = load t u) (hf : ∀ u, load (s ∘ i) u = load (t ∘ j) u) :
    ∃ e : A ≃ B, (∀ z, e (i z) = j z) ∧ (∀ a, a ∉ Set.range i → t (e a) = s a) := by
  let sa := fun a : {a // a ∉ Set.range i} => s a.val
  let tb := fun b : {b // b ∉ Set.range j} => t b.val
  have hrest (u : U) : load sa u = load tb u := by
    have hu := h u
    rw [load_split s i hi, load_split t j hj, hf u] at hu
    exact Nat.add_left_cancel hu
  let d (u : U) : {a // sa a = u} ≃ {b // tb b = u} :=
    Classical.choice (Finite.card_eq.mp (hrest u))
  let D := Equiv.ofFiberEquiv (f := sa) (g := tb) d
  let e := (splitRange i hi).symm.trans
    ((Equiv.sumCongr (Equiv.refl T) D).trans (splitRange j hj))
  refine ⟨e, ?_, ?_⟩
  · intro z
    have hz : (splitRange i hi).symm (i z) = Sum.inl z :=
      (splitRange i hi).symm_apply_apply (Sum.inl z)
    rw [show e (i z) = _ from Equiv.trans_apply _ _ _, hz]
    rfl
  · intro a ha
    have ha' : (splitRange i hi).symm a = Sum.inr ⟨a, ha⟩ :=
      (splitRange i hi).symm_apply_apply (Sum.inr ⟨a, ha⟩)
    rw [show e a = _ from Equiv.trans_apply _ _ _, ha']
    exact Equiv.ofFiberEquiv_map (f := sa) (g := tb) d ⟨a, ha⟩

end Martin.Deletion
