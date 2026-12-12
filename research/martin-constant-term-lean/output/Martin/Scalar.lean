import Martin.Relation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Change of coefficient field for the weights

The moments still have rational coefficients. Only the multipliers are
extended, for instance to complex rational functions. Testing against
rational linear forms requires no finite-dimensional hypothesis on the field.
For mixed moments we retain one common starting point before testing.
-/

noncomputable section
open Filter ResearchAtlas.Atlas0025MartinSequenceCompleteness
open scoped Classical

namespace Martin

variable {K : Type*} [Field K] [CharZero K] {ι : Type*}

private theorem dual_mul (l : Module.Dual ℚ K) (x : K) (q : ℚ) :
    l (x * (q : K)) = l x * q := by
  rw [mul_comm, ← smul_eq_mul, Rat.cast_smul_eq_qsmul, map_smul, smul_eq_mul, mul_comm]

private theorem dual_polynomial (l : Module.Dual ℚ K) (P : Polynomial K) :
    ∃ Q : Polynomial ℚ, ∀ n : ℕ, l (P.eval ↑n) = Q.eval ↑n := by
  induction P using Polynomial.induction_on' with
  | add P R hp hr =>
    obtain ⟨Q, hQ⟩ := hp
    obtain ⟨S, hS⟩ := hr
    exact ⟨Q + S, fun n => by rw [Polynomial.eval_add, map_add, hQ, hS, Polynomial.eval_add]⟩
  | monomial k a =>
    refine ⟨Polynomial.monomial k (l a), fun n => ?_⟩
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    simpa only [Rat.cast_pow, Rat.cast_natCast] using dual_mul l a ((n : ℚ) ^ k)

private theorem dual_sum (l : Module.Dual ℚ K) {P : ι → Polynomial K} {Q : ι → Polynomial ℚ}
    (he : ∀ i, ∀ n : ℕ, l ((P i).eval ↑n) = (Q i).eval ↑n)
    (s : Finset ι) (a : ι → ℚ) (n : ℕ) :
    l (∑ i ∈ s, (P i).eval ↑n * (a i : K)) = ∑ i ∈ s, (Q i).eval ↑n * a i := by
  simp only [map_sum, dual_mul, he]

/-- The tail argument is uniform under projection to the base field.
In particular K may be ℂ. -/
theorem constant_term_grouping_field {D : ι → Type*} (s : Finset ι)
    (Φ b : (i : ι) → Laurent (D i)) (k : ι → ℕ) (P : ι → RatFunc K)
    (h : ∀ᶠ n : ℕ in atTop,
      ∑ i ∈ s, RatFunc.eval (RingHom.id K) ↑n (P i) *
        (ct (b i * Φ i ^ (n - k i)) : K) = 0) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℕ → ℚ,
      ∑ i ∈ s with moments (Φ i) = z, RatFunc.eval (RingHom.id K) ↑n (P i) *
        (ct (b i * Φ i ^ (n - k i)) : K) = 0 := by
  let A i n := ct (b i * Φ i ^ (n - k i))
  obtain ⟨R, he, _⟩ := clear_ratFunc_relation s P (fun i n => (A i n : K))
  have hk : ∀ᶠ n : ℕ in atTop, ∀ i ∈ s, k i ≤ n :=
    (eventually_all_finset s).mpr fun _ _ => eventually_ge_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hk.and (he.and h))
  refine eventually_atTop.mpr ⟨N, fun n hn z => ?_⟩
  apply ((hN n hn).2.1 _ (Finset.filter_subset _ _)).mp
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro l
  choose Q hQ using fun i => dual_polynomial l (R i)
  rw [dual_sum l hQ _ (fun i => A i n)]
  refine grouping_from s Φ b k Q N (hN N le_rfl).1 ?_ n hn z
  intro r hr
  have hz := ((hN r hr).2.1 s (Finset.Subset.refl _)).mpr (hN r hr).2.2
  change ∑ i ∈ s, (Q i).eval ↑r * A i r = 0
  rw [← dual_sum l hQ, hz, map_zero]

variable {V E : ι → Type*} [∀ i, Finite (V i)] [∀ i, Finite (E i)]
    (s : Finset ι) (G : (i : ι) → Graph (V i) (E i))
    (hG : ∀ i ∈ s, IsPrimitiveCompletion (G i)) (v : (i : ι) → (G i).vertexSet)

include hG

/-- Over any characteristic-zero coefficient field, polynomial relations
among raw Martin sequences cancel in each identical class. -/
theorem martin_polynomial_relation_field (P : ι → Polynomial K) (q a : ℕ) (hq : 0 < q) :
    (∀ᶠ n : ℕ in atTop, n ≡ a [MOD q] →
      ∑ i ∈ s, (P i).eval ↑n * (martinTerm ((G i).deleteVerts {(v i).val}) n : K) = 0) ↔
    ∀ z : ℕ → ℕ, ∑ i ∈ s with martinTerm ((G i).deleteVerts {(v i).val}) = z, P i = 0 := by
  let M i := martinTerm ((G i).deleteVerts {(v i).val})
  constructor
  · intro h z
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono ?_
    rintro _ ⟨n, rfl⟩
    apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
    intro l
    choose Q hQ using fun i => dual_polynomial l (P i)
    have h' : ∀ᶠ r : ℕ in atTop, r ≡ a [MOD q] →
        ∑ i ∈ s, (Q i).eval ↑r * (M i r : ℚ) = 0 := by
      filter_upwards [h] with r hr ha
      rw [← dual_sum l hQ]
      simp only [Rat.cast_natCast, M, hr ha, map_zero]
    have hz := (martin_polynomial_relation s G hG v Q q a hq).mp h' z
    rw [Polynomial.eval_finsetSum, map_sum]
    simp only [hQ]
    rw [← Polynomial.eval_finsetSum, hz, Polynomial.eval_zero]
  · intro h
    refine Eventually.of_forall fun n _ => ?_
    rw [← Finset.sum_fiberwise_of_maps_to (t := s.image M) (g := M)
      (fun i hi => Finset.mem_image_of_mem M hi)]
    refine Finset.sum_eq_zero fun z _ => ?_
    have hz : (∑ i ∈ s with M i = z, P i) = 0 := h z
    calc
      _ = (∑ i ∈ s with M i = z, P i).eval ↑n * (z n : K) := by
        rw [Polynomial.eval_finsetSum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi => congrArg ((P i).eval ↑n * ·)
          (congrArg Nat.cast (congrFun (Finset.mem_filter.mp hi).2 n))
      _ = 0 := by rw [hz, Polynomial.eval_zero, zero_mul]

/-- This includes the complex-rational-function strengthening of the
discrete independence result. The periods are not involved. -/
theorem martin_rational_relation_field (P : ι → RatFunc K) (q a : ℕ) (hq : 0 < q) :
    (∀ᶠ n : ℕ in atTop, n ≡ a [MOD q] →
      ∑ i ∈ s, RatFunc.eval (RingHom.id K) ↑n (P i) *
        (martinTerm ((G i).deleteVerts {(v i).val}) n : K) = 0) ↔
    ∀ z : ℕ → ℕ, ∑ i ∈ s with martinTerm ((G i).deleteVerts {(v i).val}) = z, P i = 0 := by
  obtain ⟨Q, heval, hsum⟩ := clear_ratFunc_relation s P
    (fun i n => (martinTerm ((G i).deleteVerts {(v i).val}) n : K))
  constructor
  · intro h z
    apply (hsum _ (Finset.filter_subset _ _)).mp
    apply (martin_polynomial_relation_field s G hG v Q q a hq).mp _ z
    filter_upwards [h, heval] with n hn he ha
    exact (he s (Finset.Subset.refl _)).mpr (hn ha)
  · intro h
    have h' := (martin_polynomial_relation_field s G hG v Q q a hq).mpr
      (fun z => (hsum _ (Finset.filter_subset _ _)).mpr (h z))
    filter_upwards [h', heval] with n hn he ha
    exact (he s (Finset.Subset.refl _)).mp (hn ha)

end Martin
