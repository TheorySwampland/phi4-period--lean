import Martin.Symanzik
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Tactic.Ring

/-!
# Real torus evaluation and the projective chart

The free coordinates and the extension by one coincide with the expressions inside
the Atlas definition of `period`. This file only compares Laurent polynomials and
their evaluations. No convergence or integral identity enters the proof.
-/

noncomputable section
open AddMonoidAlgebra (single)
open ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Classical Graph

namespace Martin

variable {V E : Type*}

/-- Edge variables remaining after one actual edge is fixed to one. -/
abbrev FreeEdge (H : Graph V E) (e₀ : H.edgeSet) :=
  {e : E // e ∈ H.edgeSet ∧ e ≠ e₀.val}

theorem card_freeEdge (H : Graph V E) (e₀ : H.edgeSet) :
    Nat.card (FreeEdge H e₀) = H.edgeSet.ncard - 1 :=
  Set.ncard_sdiff_singleton_of_mem e₀.property

/-- Restricting exponent vectors omits the fixed and inactive edge coordinates. -/
def restrictExponent (H : Graph V E) (e₀ : H.edgeSet) :
    (E → ℤ) →+ (FreeEdge H e₀ → ℤ) where
  toFun v e := v e.val
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Specialization of the fixed and inactive coordinates to one. -/
def chartHom (H : Graph V E) (e₀ : H.edgeSet) :
    Laurent E →+* Laurent (FreeEdge H e₀) :=
  AddMonoidAlgebra.mapDomainRingHom ℚ (restrictExponent H e₀)

theorem chartHom_single (H : Graph V E) (e₀ : H.edgeSet) (v : E → ℤ) (a : ℚ) :
    chartHom H e₀ (single v a) = single (restrictExponent H e₀ v) a :=
  AddMonoidAlgebra.mapDomain_single

/-- The projective Laurent polynomial in precisely the free coordinates of the chart. -/
def phiChart [Finite V] [Finite E] (H : Graph V E) (e₀ : H.edgeSet) :
    Laurent (FreeEdge H e₀) := chartHom H e₀ (phi H)

section Homogeneity

variable [Finite V] [Fintype E] {H : Graph V E}

omit [Finite V] in
private theorem sum_edgeVector (H : Graph V E) :
    ∑ e, edgeVector H e = (H.edgeSet.ncard : ℤ) := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact (Finset.sum_boole (· ∈ H.edgeSet) Finset.univ).trans
    (congrArg Nat.cast (Fintype.card_subtype (· ∈ H.edgeSet)).symm)

private theorem sum_treeVector (T : Tree H) :
    ∑ e, treeVector T e = ((H.vertexSet.ncard - 1 : ℕ) : ℤ) := by
  rw [← T.property.2.1, Nat.add_sub_cancel]
  simp [treeVector]

/-- The total degree is the same for each tuple, before any like terms are collected. -/
theorem tupleExponent_sum {r : ℕ} (T : Fin (2 * r) → Tree H) :
    ∑ e, tupleExponent T e =
      (r : ℤ) * ((H.edgeSet.ncard : ℤ) - 2 * ((H.vertexSet.ncard - 1 : ℕ) : ℤ)) := by
  simp only [tupleExponent, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
    Finset.sum_sub_distrib, ← Finset.smul_sum, sum_edgeVector]
  rw [Finset.sum_comm]
  simp only [sum_treeVector, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

end Homogeneity

section Specialization

variable [Finite V] [Finite E] {H : Graph V E}

/-- For a graph with twice as many edges as a spanning tree, the omitted
exponent is forced by all the others. -/
theorem restrictExponent_eq_zero_iff (e₀ : H.edgeSet)
    (h : H.edgeSet.ncard = 2 * (H.vertexSet.ncard - 1))
    {r : ℕ} (T : Fin (2 * r) → Tree H) :
    restrictExponent H e₀ (tupleExponent T) = 0 ↔ tupleExponent T = 0 := by
  let := Fintype.ofFinite E
  refine ⟨fun hproj => ?_, fun ht => by rw [ht, map_zero]⟩
  have hrest : ∀ e, e ≠ e₀.val → tupleExponent T e = 0 := by
    intro e he
    by_cases hmem : e ∈ H.edgeSet
    · exact congrFun hproj ⟨e, hmem, he⟩
    · exact tupleExponent_of_notMem T hmem
  have hsum := tupleExponent_sum T
  rw [Fintype.sum_eq_single e₀.val hrest, h] at hsum
  funext e
  by_cases he : e = e₀.val
  · subst e
    simpa using hsum
  · exact hrest e he

/-- Every constant term is unchanged by the choice of affine chart. -/
theorem moments_phiChart (H : Graph V E) (e₀ : H.edgeSet)
    (h : H.edgeSet.ncard = 2 * (H.vertexSet.ncard - 1)) (r : ℕ) :
    moments (phiChart H e₀) r = moments (phi H) r := by
  let := Fintype.ofFinite E
  simp only [moments, phiChart, ← map_pow, phi_pow, map_sum, chartHom_single, ct,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, restrictExponent_eq_zero_iff e₀ h]

end Specialization

section Evaluation

variable [Fintype E]

private def monomialValue (x : E → ℝ) (hx : ∀ e, x e ≠ 0) :
    Multiplicative (E → ℤ) →* ℝ where
  toFun v := ∏ e, x e ^ v.toAdd e
  map_one' := by simp
  map_mul' a b := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ => zpow_add₀ (hx e) (a.toAdd e) (b.toAdd e)

/-- Evaluation at an arbitrary real torus point. -/
def torusEval (x : E → ℝ) (hx : ∀ e, x e ≠ 0) : Laurent E →+* ℝ :=
  AddMonoidAlgebra.liftNCRingHom (algebraMap ℚ ℝ) (monomialValue x hx)
    (fun _ _ => Commute.all _ _)

theorem torusEval_single (x : E → ℝ) (hx : ∀ e, x e ≠ 0)
    (v : E → ℤ) (a : ℚ) :
    torusEval x hx (single v a) = (a : ℝ) * ∏ e, x e ^ v e := by
  rw [torusEval, AddMonoidAlgebra.liftNCRingHom_single]
  rfl

/-- Extension to the original parameter type, as in the Atlas integrand. -/
def chartParameter (H : Graph V E) (e₀ : H.edgeSet) (x : FreeEdge H e₀ → ℝ) (e : E) : ℝ :=
  if h : e ∈ H.edgeSet ∧ e ≠ e₀.val then x ⟨e, h⟩ else 1

omit [Fintype E] in
theorem chartParameter_ne (H : Graph V E) (e₀ : H.edgeSet)
    (x : FreeEdge H e₀ → ℝ) (hx : ∀ e, x e ≠ 0) (e : E) :
    chartParameter H e₀ x e ≠ 0 := by
  unfold chartParameter
  split
  · apply hx
  · exact one_ne_zero

theorem chartParameter_prod (H : Graph V E) (e₀ : H.edgeSet) (x : FreeEdge H e₀ → ℝ) :
    ∏ e ∈ H.edgeSet.toFinset, chartParameter H e₀ x e = ∏ e, x e := by
  rw [← Finset.prod_ite_mem_eq]
  symm
  refine Fintype.prod_of_injective (fun i : FreeEdge H e₀ => i.val)
    Subtype.val_injective _ _ ?_ ?_
  · intro e he
    have h : ¬(e ∈ H.edgeSet ∧ e ≠ e₀.val) := fun p => he ⟨⟨e, p⟩, rfl⟩
    simp [chartParameter, h]
  · intro e
    simp [chartParameter, e.property.1, e.property.2]

theorem torusEval_chartHom (H : Graph V E) (e₀ : H.edgeSet)
    (x : FreeEdge H e₀ → ℝ) (hx : ∀ e, x e ≠ 0) (f : Laurent E) :
    torusEval x hx (chartHom H e₀ f) =
      torusEval (chartParameter H e₀ x) (chartParameter_ne H e₀ x hx) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | single v a =>
    rw [chartHom_single, torusEval_single, torusEval_single]
    congr 1
    refine Fintype.prod_of_injective (fun i : FreeEdge H e₀ => i.val)
      Subtype.val_injective _ _ ?_ ?_
    · intro e he
      have h : ¬(e ∈ H.edgeSet ∧ e ≠ e₀.val) := fun p => he ⟨⟨e, p⟩, rfl⟩
      simp [chartParameter, h]
    · intro e
      simp [chartParameter, e.property.1, e.property.2, restrictExponent]

variable [Finite V]

/-- Evaluation agrees with the *actual* polynomial used by the Atlas definition. -/
theorem torusEval_psi (H : Graph V E) (x : E → ℝ) (hx : ∀ e, x e ≠ 0) :
    torusEval x hx (psi H) = symanzik H x := by
  have hset : ∀ T : Finset E,
      T ∈ H.edgeSet.toFinset.powerset.filter (IsSpanningTree H) ↔ IsSpanningTree H T := by
    intro T
    rw [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
    exact fun ht e he => Set.mem_toFinset.mpr (ht.1 he)
  rw [psi_eq_sum, map_sum]
  unfold symanzik
  dsimp only
  rw [Finset.sum_subtype _ hset]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [torusEval_single, Rat.cast_one, one_mul, ← Finset.prod_ite_mem_eq (H.edgeSet.toFinset \ T.val) x]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases he : e ∈ T.val
  · have hmem : e ∈ H.edgeSet := T.property.1 he
    simp [edgeVector, treeVector, he, hmem]
  · by_cases hmem : e ∈ H.edgeSet <;> simp [edgeVector, treeVector, he, hmem]

theorem torusEval_phi (H : Graph V E) (x : E → ℝ) (hx : ∀ e, x e ≠ 0) :
    torusEval x hx (phi H) = symanzik H x ^ 2 / ∏ e ∈ H.edgeSet.toFinset, x e := by
  rw [phi, map_mul, map_pow, torusEval_psi, torusEval_single, Rat.cast_one, one_mul,
    div_eq_mul_inv, ← Finset.prod_ite_mem_eq H.edgeSet.toFinset x, ← Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases he : e ∈ H.edgeSet <;> simp [edgeVector, he]

/-- Chart evaluation is the normalized Symanzik expression in the free edge variables. -/
theorem torusEval_phiChart (H : Graph V E) (e₀ : H.edgeSet)
    (x : FreeEdge H e₀ → ℝ) (hx : ∀ e, x e ≠ 0) :
    torusEval x hx (phiChart H e₀) =
      symanzik H (chartParameter H e₀ x) ^ 2 / ∏ e, x e := by
  rw [phiChart, torusEval_chartHom, torusEval_phi, chartParameter_prod]

end Evaluation

end Martin
