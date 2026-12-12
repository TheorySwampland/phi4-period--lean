import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.ByContra

/-!
# Partition under two submodular bounds

To allocate a fresh element to one side, subtract its cost on that side
after adjoining it to every test set. If both choices fail, the union
and intersection of two witnesses contradict the original bounds.
Only the final sizes of the two parts are needed for tree packing.
-/

open Finset

namespace Martin

variable {E : Type*} [DecidableEq E]

private def Capacity (f : Finset E → ℕ) : Prop :=
  Monotone f ∧ ∀ a b, f (a ∪ b) + f (a ∩ b) ≤ f a + f b

private def CanAssign (e : E) (s : Finset E) (f g : Finset E → ℕ) : Prop :=
  0 < f {e} ∧ ∀ a ⊆ s, a.card + 1 ≤ f (insert e a) + g a

private def HasPartition (s : Finset E) (f g : Finset E → ℕ) : Prop :=
  ∃ a b : Finset E, Disjoint a b ∧ a ∪ b = s ∧ a.card ≤ f a ∧ b.card ≤ g b

/-- A singleton of capacity zero cannot increase the bound on any set. -/
private theorem assign_forced {s : Finset E} {e : E} (he : e ∉ s)
    {f g : Finset E → ℕ} (hg : Capacity g) (hz : g {e} = 0)
    (h : ∀ a ⊆ insert e s, a.card ≤ f a + g a) : CanAssign e s f g := by
  constructor
  · have h₀ := h {e} (singleton_subset_iff.mpr (mem_insert_self e s))
    rw [card_singleton, hz, Nat.add_zero] at h₀
    exact h₀
  intro a ha
  have h₁ := h _ (insert_subset_insert e ha)
  rw [card_insert_of_notMem (fun x => he (ha x))] at h₁
  have h₂ := hg.2 {e} a
  rw [singleton_union, hz] at h₂
  omega

private theorem assign_or {s : Finset E} {e : E} (he : e ∉ s)
    {f g : Finset E → ℕ} (hf : Capacity f) (hg : Capacity g)
    (h : ∀ a ⊆ insert e s, a.card ≤ f a + g a) :
    CanAssign e s f g ∨ CanAssign e s g f := by
  by_cases h₁ : f {e} = 0
  · exact .inr (assign_forced he hf h₁ (fun a ha => (h a ha).trans_eq (Nat.add_comm ..)))
  by_cases h₂ : g {e} = 0
  · exact .inl (assign_forced he hg h₂ h)
  unfold CanAssign
  rw [and_iff_right (Nat.pos_of_ne_zero h₁), and_iff_right (Nat.pos_of_ne_zero h₂)]
  by_contra! hfail
  obtain ⟨⟨a, ha, hA⟩, b, hb, hB⟩ := hfail
  have hu := union_subset ha hb
  have hU := h _ (insert_subset_insert e hu)
  rw [card_insert_of_notMem (fun x => he (hu x))] at hU
  have hI := h (a ∩ b) (inter_subset_left.trans (ha.trans (subset_insert e s)))
  have hf' := hf.2 (insert e a) b
  have hg' := hg.2 a (insert e b)
  rw [insert_union, insert_inter_of_notMem (fun x => he (hb x))] at hf'
  rw [union_insert, inter_insert_of_notMem (fun x => he (ha x))] at hg'
  have hcard := card_union_add_card_inter a b
  omega

private theorem partition_aux (s : Finset E) (f g : Finset E → ℕ)
    (hf : Capacity f) (hg : Capacity g) (h : ∀ a ⊆ s, a.card ≤ f a + g a) :
    HasPartition s f g := by
  induction s using Finset.induction_on generalizing f g with
  | empty => exact ⟨∅, ∅, by simp, by simp, Nat.zero_le _, Nat.zero_le _⟩
  | @insert e s he ih =>
    have step (u v : Finset E → ℕ) (hu : Capacity u) (hv : Capacity v)
        (hchoose : CanAssign e s u v) : HasPartition (insert e s) u v := by
      let u' := fun a => u (insert e a) - 1
      have hpos (a : Finset E) : 0 < u (insert e a) :=
        hchoose.1.trans_le (hu.1 (singleton_subset_iff.mpr (mem_insert_self e a)))
      have hu' : Capacity u' := by
        refine ⟨fun _ _ hab => Nat.sub_le_sub_right (hu.1 (insert_subset_insert e hab)) 1, ?_⟩
        intro a b
        have hsub := hu.2 (insert e a) (insert e b)
        rw [← insert_union_distrib, ← insert_inter_distrib] at hsub
        have hU := hpos (a ∪ b)
        have hI := hpos (a ∩ b)
        dsimp [u']
        omega
      obtain ⟨a, b, hd, hab, ha, hb⟩ := ih u' v hu' hv (by
        intro a ha
        have hbound := hchoose.2 a ha
        dsimp [u']
        omega)
      rw [← hab, mem_union, not_or] at he
      refine ⟨insert e a, b, disjoint_insert_left.mpr ⟨he.2, hd⟩, ?_, ?_, hb⟩
      · rw [insert_union, hab]
      · rw [card_insert_of_notMem he.1]
        have hpa := hpos a
        dsimp [u'] at ha
        omega
    rcases assign_or he hf hg h with hfg | hgf
    · exact step f g hf hg hfg
    · obtain ⟨b, a, hd, hab, hb, ha⟩ := step g f hg hf hgf
      exact ⟨a, b, hd.symm, (union_comm a b).trans hab, ha, hb⟩

/-- A finite set in which each subset uses at most twice its monotone
submodular capacity can be partitioned into two parts within capacity. -/
theorem partition_two (s : Finset E) (f : Finset E → ℕ) (hm : Monotone f)
    (hsub : ∀ a b, f (a ∪ b) + f (a ∩ b) ≤ f a + f b)
    (h : ∀ a ⊆ s, a.card ≤ 2 * f a) :
    ∃ a b : Finset E, Disjoint a b ∧ a ∪ b = s ∧ a.card ≤ f a ∧ b.card ≤ f b :=
  partition_aux s f f ⟨hm, hsub⟩ ⟨hm, hsub⟩ (fun a ha => by
    simpa only [Nat.two_mul] using h a ha)

end Martin
