# 最终类型

下列逐字摘自 [Lean 输出](verification/Audit.log)，保留隐式参数、类型类和传递公理。完整清单见[源码索引](verification/source.tsv)。符号与范围见[结果说明](RESULT.md)。

## 常数项分组

### `constant_term_grouping`

[源码](../output/Martin/Grouping.lean#L52) · [输出](verification/Audit.log#L806)

```text
@Martin.constant_term_grouping : ∀ {ι : Type u_1} {D : ι → Type u_2} (s : Finset ι)
  (Φ b : (i : ι) → Martin.Laurent (D i)) (k : ι → ℕ) (P : ι → Polynomial ℚ),
  (∀ᶠ (n : ℕ) in Filter.atTop, ∑ i ∈ s, Polynomial.eval (↑n) (P i) * Martin.ct (b i * Φ i ^ (n - k i)) = 0) →
    ∀ᶠ (n : ℕ) in Filter.atTop,
      ∀ (z : ℕ → ℚ),
        ∑ i ∈ s with Martin.moments (Φ i) = z, Polynomial.eval (↑n) (P i) * Martin.ct (b i * Φ i ^ (n - k i)) = 0
'Martin.constant_term_grouping' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `grouping_from`

[源码](../output/Martin/Grouping.lean#L40) · [输出](verification/Audit.log#L800)

```text
@Martin.grouping_from : ∀ {ι : Type u_1} {D : ι → Type u_2} (s : Finset ι) (Φ b : (i : ι) → Martin.Laurent (D i))
  (k : ι → ℕ) (P : ι → Polynomial ℚ) (N : ℕ),
  (∀ i ∈ s, k i ≤ N) →
    (∀ (n : ℕ), N ≤ n → ∑ i ∈ s, Martin.term (Φ i) (b i) (k i) (P i) n = 0) →
      ∀ (n : ℕ), N ≤ n → ∀ (z : ℕ → ℚ), ∑ i ∈ s with Martin.moments (Φ i) = z, Martin.term (Φ i) (b i) (k i) (P i) n = 0
'Martin.grouping_from' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `constant_term_grouping_ratFunc`

[源码](../output/Martin/Rational.lean#L86) · [输出](verification/Audit.log#L1028)

```text
@Martin.constant_term_grouping_ratFunc : ∀ {ι : Type u_1} {D : ι → Type u_2} (s : Finset ι)
  (Φ b : (i : ι) → Martin.Laurent (D i)) (k : ι → ℕ) (P : ι → RatFunc ℚ),
  (∀ᶠ (n : ℕ) in Filter.atTop,
      ∑ i ∈ s, RatFunc.eval (RingHom.id ℚ) (↑n) (P i) * Martin.ct (b i * Φ i ^ (n - k i)) = 0) →
    ∀ᶠ (n : ℕ) in Filter.atTop,
      ∀ (z : ℕ → ℚ),
        ∑ i ∈ s with Martin.moments (Φ i) = z,
            RatFunc.eval (RingHom.id ℚ) (↑n) (P i) * Martin.ct (b i * Φ i ^ (n - k i)) =
          0
'Martin.constant_term_grouping_ratFunc' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `constant_term_grouping_field`

[源码](../output/Martin/Scalar.lean#L45) · [输出](verification/Audit.log#L1543)

```text
@Martin.constant_term_grouping_field : ∀ {K : Type u_1} [inst : Field K] [CharZero K] {ι : Type u_2} {D : ι → Type u_3}
  (s : Finset ι) (Φ b : (i : ι) → Martin.Laurent (D i)) (k : ι → ℕ) (P : ι → RatFunc K),
  (∀ᶠ (n : ℕ) in Filter.atTop,
      ∑ i ∈ s, RatFunc.eval (RingHom.id K) (↑n) (P i) * ↑(Martin.ct (b i * Φ i ^ (n - k i))) = 0) →
    ∀ᶠ (n : ℕ) in Filter.atTop,
      ∀ (z : ℕ → ℚ),
        ∑ i ∈ s with Martin.moments (Φ i) = z,
            RatFunc.eval (RingHom.id K) (↑n) (P i) * ↑(Martin.ct (b i * Φ i ^ (n - k i))) =
          0
'Martin.constant_term_grouping_field' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `mixed_lucas`

[源码](../output/Martin/Lucas.lean#L81) · [输出](verification/Audit.log#L249)

```text
@Martin.mixed_lucas : ∀ {σ : Type u_1} (f g : Martin.Laurent σ),
  ∀ᶠ (p : Martin.PrimeIndex) in Filter.atTop, Martin.Agree p (Martin.ct (f * g ^ ↑p)) (Martin.ct f * Martin.ct g)
'Martin.mixed_lucas' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `shifted_lucas`

[源码](../output/Martin/Lucas.lean#L101) · [输出](verification/Audit.log#L252)

```text
@Martin.shifted_lucas : ∀ {σ : Type u_1} (f b : Martin.Laurent σ) (k r m : ℕ),
  k ≤ r →
    ∀ᶠ (p : Martin.PrimeIndex) in Filter.atTop,
      Martin.Agree p (Martin.ct (b * f ^ (r + ↑p * m - k))) (Martin.ct (b * f ^ (r - k)) * Martin.moments f m)
'Martin.shifted_lucas' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 原始计数

### `martin_count`

[源码](../output/Martin/Count.lean#L23) · [输出](verification/Audit.log#L502)

```text
@Martin.martin_count : ∀ {V : Type u_1} {E : Type u_2} [inst : Finite V] [inst_1 : Finite E] (H : Graph V E),
  2 ≤ H.vertexSet.ncard →
    ∀ (r : ℕ),
      (2 * r).factorial * ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm H r =
        r.factorial ^ H.edgeSet.ncard * Martin.tupleCount H r
'Martin.martin_count' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `martin_moments_deletion`

[源码](../output/Martin/Count.lean#L48) · [输出](verification/Audit.log#L524)

```text
@Martin.martin_moments_deletion : ∀ {V : Type u_1} {E : Type u_2} [inst : Finite V] [inst_1 : Finite E] (G : Graph V E),
  ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion G →
    ∀ (v : ↑G.vertexSet) (r : ℕ),
      ↑(2 * r).factorial * ↑(ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (G.deleteVerts {↑v}) r) =
        ↑r.factorial ^ (2 * (G.vertexSet.ncard - 2)) * Martin.moments (Martin.phi (G.deleteVerts {↑v})) r
'Martin.martin_moments_deletion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `martin_coefficient_deletion`

[源码](../output/Martin/Coefficient.lean#L33) · [输出](verification/Audit.log#L853)

```text
@Martin.martin_coefficient_deletion : ∀ {V : Type u_1} {E : Type u_2} [inst : Finite V] [inst_1 : Finite E]
  (G : Graph V E),
  ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion G →
    ∀ (v : ↑G.vertexSet) (r : ℕ),
      have H := G.deleteVerts {↑v};
      ↑(2 * r).factorial * ↑(ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm H r) =
        ↑r.factorial ^ (2 * (G.vertexSet.ncard - 2)) * (Martin.psi H ^ (2 * r)).coeff (r • Martin.edgeVector H)
'Martin.martin_coefficient_deletion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `martin_chart_deletion`

[源码](../output/Martin/Coefficient.lean#L48) · [输出](verification/Audit.log#L866)

```text
@Martin.martin_chart_deletion : ∀ {V : Type u_1} {E : Type u_2} [inst : Finite V] [inst_1 : Finite E] (G : Graph V E),
  ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion G →
    ∀ (v : ↑G.vertexSet) (e₀ : ↑(G.deleteVerts {↑v}).edgeSet) (r : ℕ),
      ↑(2 * r).factorial * ↑(ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (G.deleteVerts {↑v}) r) =
        ↑r.factorial ^ (2 * (G.vertexSet.ncard - 2)) * Martin.moments (Martin.phiChart (G.deleteVerts {↑v}) e₀) r
'Martin.martin_chart_deletion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `torusEval_phiChart`

[源码](../output/Martin/Chart.lean#L212) · [输出](verification/Audit.log#L195)

```text
@Martin.torusEval_phiChart : ∀ {V : Type u_1} {E : Type u_2} [inst : Fintype E] [inst_1 : Finite V] (H : Graph V E)
  (e₀ : ↑H.edgeSet) (x : Martin.FreeEdge H e₀ → ℝ) (hx : ∀ (e : Martin.FreeEdge H e₀), x e ≠ 0),
  (Martin.torusEval x hx) (Martin.phiChart H e₀) =
    ResearchAtlas.Atlas0025MartinSequenceCompleteness.symanzik H (Martin.chartParameter H e₀ x) ^ 2 / ∏ e, x e
'Martin.torusEval_phiChart' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `tree_partition_deletion_eq`

[源码](../output/Martin/Deletion.lean#L36) · [输出](verification/Audit.log#L1437)

```text
@Martin.tree_partition_deletion_eq : ∀ {V : Type u_1} {E : Type u_2} [inst : Finite V] [Finite E] (G : Graph V E)
  (k : ℕ),
  3 ≤ G.vertexSet.ncard →
    (∀ u ∈ G.vertexSet, (Graph.incidenceSet u).ncard + (Graph.loopSet u).ncard = 2 * k) →
      ∀ (v w : ↑G.vertexSet),
        Nat.card (Martin.TreePartition (G.deleteVerts {↑v}) k) = Nat.card (Martin.TreePartition (G.deleteVerts {↑w}) k)
'Martin.tree_partition_deletion_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `martin_deletion_eq`

[源码](../output/Martin/Deletion.lean#L51) · [输出](verification/Audit.log#L1444)

```text
@Martin.martin_deletion_eq : ∀ {V : Type u_1} {E : Type u_2} [inst : Finite V] [inst_1 : Finite E] (G : Graph V E),
  3 ≤ G.vertexSet.ncard →
    (∀ u ∈ G.vertexSet, (Graph.incidenceSet u).ncard + (Graph.loopSet u).ncard = 4) →
      ∀ (v w : ↑G.vertexSet),
        ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (G.deleteVerts {↑v}) =
          ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (G.deleteVerts {↑w})
'Martin.martin_deletion_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `chart_deletion_eq`

[源码](../output/Martin/Deletion.lean#L61) · [输出](verification/Audit.log#L1451)

```text
@Martin.chart_deletion_eq : ∀ {V : Type u_1} {E : Type u_2} [inst : Finite V] [inst_1 : Finite E] (G : Graph V E),
  ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion G →
    ∀ (v w : ↑G.vertexSet) (e : ↑(G.deleteVerts {↑v}).edgeSet) (d : ↑(G.deleteVerts {↑w}).edgeSet),
      Martin.moments (Martin.phiChart (G.deleteVerts {↑v}) e) = Martin.moments (Martin.phiChart (G.deleteVerts {↑w}) d)
'Martin.chart_deletion_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `tupleCount_digits`

[源码](../output/Martin/Digit.lean#L90) · [输出](verification/Audit.log#L271)

```text
@Martin.tupleCount_digits : ∀ {V : Type u_1} {E : Type u_2} [inst : Finite V] [Finite E] (H : Graph V E) (p : ℕ),
  Nat.Prime p → ∀ (n : ℕ), Martin.tupleCount H n ≡ (List.map (Martin.tupleCount H) (p.digits n)).prod [MOD p]
'Martin.tupleCount_digits' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 正性与增长

### `complementary_trees_deletion`

[源码](../output/Martin/Packing.lean#L52) · [输出](verification/Audit.log#L363)

```text
@Martin.complementary_trees_deletion : ∀ {V : Type u_1} {E : Type u_2} [inst : Finite V] [inst_1 : Finite E]
  (G : Graph V E),
  ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion G →
    ∀ (v : ↑G.vertexSet), ∃ A B, Disjoint ↑A ↑B ∧ ↑(↑A ∪ ↑B) = (G.deleteVerts {↑v}).edgeSet
'Martin.complementary_trees_deletion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `choose_le_tupleCount_deletion`

[源码](../output/Martin/Bound.lean#L68) · [输出](verification/Audit.log#L562)

```text
@Martin.choose_le_tupleCount_deletion : ∀ {V : Type u_1} {E : Type u_2} [inst : Finite V] [inst_1 : Finite E]
  (G : Graph V E),
  ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion G →
    ∀ (v : ↑G.vertexSet) (r : ℕ), (2 * r).choose r ≤ Martin.tupleCount (G.deleteVerts {↑v}) r
'Martin.choose_le_tupleCount_deletion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `tupleCount_le`

[源码](../output/Martin/Bound.lean#L60) · [输出](verification/Audit.log#L559)

```text
@Martin.tupleCount_le : ∀ {V : Type u_1} {E : Type u_2} [inst : Finite V] [Finite E] (H : Graph V E) (r : ℕ),
  Martin.tupleCount H r ≤ Nat.card (Martin.Tree H) ^ (2 * r)
'Martin.tupleCount_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `martinTerm_pos_deletion`

[源码](../output/Martin/Bound.lean#L92) · [输出](verification/Audit.log#L575)

```text
@Martin.martinTerm_pos_deletion : ∀ {V : Type u_1} {E : Type u_2} [inst : Finite V] [inst_1 : Finite E] (G : Graph V E),
  ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion G →
    ∀ (v : ↑G.vertexSet) (r : ℕ),
      0 < ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (G.deleteVerts {↑v}) r
'Martin.martinTerm_pos_deletion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `martin_log_growth`

[源码](../output/Martin/LogGrowth.lean#L67) · [输出](verification/Audit.log#L1534)

```text
@Martin.martin_log_growth : ∀ {V : Type u_1} {E : Type u_2} [inst : Finite V] [inst_1 : Finite E] (G : Graph V E),
  ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion G →
    ∀ (v : ↑G.vertexSet),
      Filter.Tendsto
        (fun r =>
          Real.log ↑(ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (G.deleteVerts {↑v}) r) /
            (↑r * Real.log ↑r))
        Filter.atTop (nhds (2 * ↑G.vertexSet.ncard - 6))
'Martin.martin_log_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `vertex_eq_of_infinite_martinTerm_eq`

[源码](../output/Martin/Growth.lean#L75) · [输出](verification/Audit.log#L1111)

```text
@Martin.vertex_eq_of_infinite_martinTerm_eq : ∀ {V : Type u_1} {E : Type u_2} [inst : Finite V] [inst_1 : Finite E]
  {V' : Type u_3} {E' : Type u_4} [inst_2 : Finite V'] [inst_3 : Finite E'] (G : Graph V E),
  ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion G →
    ∀ (v : ↑G.vertexSet) (K : Graph V' E'),
      ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion K →
        ∀ (w : ↑K.vertexSet),
          {r |
                ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (G.deleteVerts {↑v}) r =
                  ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (K.deleteVerts {↑w}) r}.Infinite →
            G.vertexSet.ncard = K.vertexSet.ncard
'Martin.vertex_eq_of_infinite_martinTerm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 恢复与识别

### `martin_tail`

[源码](../output/Martin/Tail.lean#L101) · [输出](verification/Audit.log#L833)

```text
@Martin.martin_tail : ∀ {V : Type u_1} {E : Type u_2} {W : Type u_3} {D : Type u_4} [inst : Finite V]
  [inst_1 : Finite E] [inst_2 : Finite W] [inst_3 : Finite D] (H : Graph V E) (K : Graph W D),
  2 ≤ H.vertexSet.ncard →
    2 ≤ K.vertexSet.ncard →
      (∀ᶠ (r : ℕ) in Filter.atTop,
          ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm H r =
            ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm K r) →
        ∀ (r : ℕ),
          ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm H r =
            ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm K r
'Martin.martin_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `martin_tail_deletion`

[源码](../output/Martin/Signature.lean#L24) · [输出](verification/Audit.log#L872)

```text
@Martin.martin_tail_deletion : ∀ {V : Type u_1} {E : Type u_2} {W : Type u_3} {D : Type u_4} [inst : Finite V]
  [inst_1 : Finite E] [inst_2 : Finite W] [inst_3 : Finite D] (G : Graph V E),
  ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion G →
    ∀ (v : ↑G.vertexSet) (K : Graph W D),
      ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion K →
        ∀ (w : ↑K.vertexSet),
          (∀ᶠ (r : ℕ) in Filter.atTop,
              ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (G.deleteVerts {↑v}) r =
                ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (K.deleteVerts {↑w}) r) ↔
            ∀ (r : ℕ),
              1 ≤ r →
                ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (G.deleteVerts {↑v}) r =
                  ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (K.deleteVerts {↑w}) r
'Martin.martin_tail_deletion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `martin_progression`

[源码](../output/Martin/Arithmetic.lean#L63) · [输出](verification/Audit.log#L1138)

```text
@Martin.martin_progression : ∀ {V₁ : Type u_1} {E₁ : Type u_2} {V₂ : Type u_3} {E₂ : Type u_4} [inst : Finite V₁]
  [inst_1 : Finite E₁] [inst_2 : Finite V₂] [inst_3 : Finite E₂] (G : Graph V₁ E₁),
  ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion G →
    ∀ (v : ↑G.vertexSet) (K : Graph V₂ E₂),
      ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion K →
        ∀ (w : ↑K.vertexSet) (q a : ℕ),
          0 < q →
            (∀ᶠ (n : ℕ) in Filter.atTop,
                n ≡ a [MOD q] →
                  ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (G.deleteVerts {↑v}) n =
                    ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (K.deleteVerts {↑w}) n) →
              G.vertexSet.ncard = K.vertexSet.ncard ∧
                Martin.moments (Martin.phi (G.deleteVerts {↑v})) = Martin.moments (Martin.phi (K.deleteVerts {↑w})) ∧
                  ∀ (r : ℕ),
                    ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (G.deleteVerts {↑v}) r =
                      ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (K.deleteVerts {↑w}) r
'Martin.martin_progression' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `chart_scale`

[源码](../output/Martin/Dimension.lean#L44) · [输出](verification/Audit.log#L929)

```text
@Martin.chart_scale : ∀ {V : Type u_1} {E : Type u_2} [inst : Finite V] [inst_1 : Fintype E] (G : Graph V E),
  ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion G →
    ∀ (v : ↑G.vertexSet) (e : ↑(G.deleteVerts {↑v}).edgeSet),
      let H := G.deleteVerts {↑v};
      ∃ c,
        IsLeast (Martin.positiveValues H e) c ∧
          Martin.Saddle.Scale (Martin.moments (Martin.phiChart H e)) c (Nat.card (Martin.FreeEdge H e))
'Martin.chart_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `dimension_minimum`

[源码](../output/Martin/Dimension.lean#L61) · [输出](verification/Audit.log#L937)

```text
@Martin.dimension_minimum : ∀ {V : Type u_1} {E : Type u_2} [inst : Finite V] [inst_1 : Fintype E] {W : Type u_3}
  {D : Type u_4} [inst_2 : Finite W] [inst_3 : Fintype D] (G : Graph V E),
  ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion G →
    ∀ (v : ↑G.vertexSet) (e : ↑(G.deleteVerts {↑v}).edgeSet) (K : Graph W D),
      ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion K →
        ∀ (w : ↑K.vertexSet) (d : ↑(K.deleteVerts {↑w}).edgeSet),
          (∃ᶠ (t : ℕ) in Filter.atTop,
              Martin.moments (Martin.phiChart (G.deleteVerts {↑v}) e) (t ^ 2) =
                Martin.moments (Martin.phiChart (K.deleteVerts {↑w}) d) (t ^ 2)) →
            Nat.card (Martin.FreeEdge (G.deleteVerts {↑v}) e) = Nat.card (Martin.FreeEdge (K.deleteVerts {↑w}) d) ∧
              G.vertexSet.ncard = K.vertexSet.ncard ∧
                ∃ c,
                  0 < c ∧
                    IsLeast (Martin.positiveValues (G.deleteVerts {↑v}) e) c ∧
                      IsLeast (Martin.positiveValues (K.deleteVerts {↑w}) d) c
'Martin.dimension_minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `martin_iff_moments`

[源码](../output/Martin/Dimension.lean#L118) · [输出](verification/Audit.log#L971)

```text
@Martin.martin_iff_moments : ∀ {V : Type u_1} {E : Type u_2} {W : Type u_3} {D : Type u_4} [inst : Finite V]
  [inst_1 : Finite E] [inst_2 : Finite W] [inst_3 : Finite D] (G : Graph V E),
  ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion G →
    ∀ (v : ↑G.vertexSet) (K : Graph W D),
      ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion K →
        ∀ (w : ↑K.vertexSet),
          (∀ (r : ℕ),
              1 ≤ r →
                ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (G.deleteVerts {↑v}) r =
                  ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (K.deleteVerts {↑w}) r) ↔
            Martin.moments (Martin.phi (G.deleteVerts {↑v})) = Martin.moments (Martin.phi (K.deleteVerts {↑w}))
'Martin.martin_iff_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `martin_iff_chart`

[源码](../output/Martin/Dimension.lean#L126) · [输出](verification/Audit.log#L983)

```text
@Martin.martin_iff_chart : ∀ {V : Type u_1} {E : Type u_2} {W : Type u_3} {D : Type u_4} [inst : Finite V]
  [inst_1 : Finite E] [inst_2 : Finite W] [inst_3 : Finite D] (G : Graph V E),
  ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion G →
    ∀ (v : ↑G.vertexSet) (K : Graph W D),
      ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion K →
        ∀ (w : ↑K.vertexSet) (e : ↑(G.deleteVerts {↑v}).edgeSet) (d : ↑(K.deleteVerts {↑w}).edgeSet),
          (∀ (r : ℕ),
              1 ≤ r →
                ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (G.deleteVerts {↑v}) r =
                  ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (K.deleteVerts {↑w}) r) ↔
            Martin.moments (Martin.phiChart (G.deleteVerts {↑v}) e) =
              Martin.moments (Martin.phiChart (K.deleteVerts {↑w}) d)
'Martin.martin_iff_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `martin_iff_chart_progression`

[源码](../output/Martin/Bridge.lean#L45) · [输出](verification/Audit.log#L1472)

```text
@Martin.martin_iff_chart_progression : ∀ {V : Type u_1} {E : Type u_2} {W : Type u_3} {D : Type u_4} [inst : Finite V]
  [inst_1 : Finite E] [inst_2 : Finite W] [inst_3 : Finite D] (G : Graph V E),
  ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion G →
    ∀ (v : ↑G.vertexSet) (e : ↑(G.deleteVerts {↑v}).edgeSet) (K : Graph W D),
      ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion K →
        ∀ (w : ↑K.vertexSet) (f : ↑(K.deleteVerts {↑w}).edgeSet) (q a : ℕ),
          0 < q →
            ((∀ (r : ℕ),
                1 ≤ r →
                  ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (G.deleteVerts {↑v}) r =
                    ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm (K.deleteVerts {↑w}) r) ↔
              ∀ᶠ (n : ℕ) in Filter.atTop,
                n ≡ a [MOD q] →
                  Martin.moments (Martin.phiChart (G.deleteVerts {↑v}) e) n =
                    Martin.moments (Martin.phiChart (K.deleteVerts {↑w}) f) n)
'Martin.martin_iff_chart_progression' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 关系与系数

### `martin_chart_grouping`

[源码](../output/Martin/Bridge.lean#L71) · [输出](verification/Audit.log#L1488)

```text
@Martin.martin_chart_grouping : ∀ {ι : Type u_1} {V : ι → Type u_2} {E : ι → Type u_3} [inst : ∀ (i : ι), Finite (V i)]
  [inst_1 : ∀ (i : ι), Finite (E i)] (s : Finset ι) (G : (i : ι) → Graph (V i) (E i)),
  (∀ i ∈ s, ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion (G i)) →
    ∀ (v : (i : ι) → ↑(G i).vertexSet) (e : (i : ι) → ↑((G i).deleteVerts {↑(v i)}).edgeSet)
      (b : (i : ι) → Martin.Laurent (Martin.FreeEdge ((G i).deleteVerts {↑(v i)}) (e i))) (k d : ι → ℕ)
      (P : ι → Polynomial ℚ) (q a : ℕ),
      0 < q →
        (∀ᶠ (n : ℕ) in Filter.atTop,
            n ≡ a [MOD q] →
              ∑ i ∈ s,
                  ↑n.factorial ^ d i *
                    Martin.term (Martin.phiChart ((G i).deleteVerts {↑(v i)}) (e i)) (b i) (k i) (P i) n =
                0) →
          ∀ (r : ℕ),
            (∀ i ∈ s, k i ≤ r) →
              r ≡ a [MOD q] →
                ∀ (l : ℕ) (z : ℕ → ℕ),
                  ∑ i ∈ s with
                      d i = l ∧
                        ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm ((G i).deleteVerts {↑(v i)}) = z,
                      Martin.term (Martin.phiChart ((G i).deleteVerts {↑(v i)}) (e i)) (b i) (k i) (P i) r =
                    0
'Martin.martin_chart_grouping' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `martin_chart_grouping_ratFunc`

[源码](../output/Martin/Bridge.lean#L96) · [输出](verification/Audit.log#L1511)

```text
@Martin.martin_chart_grouping_ratFunc : ∀ {ι : Type u_1} {V : ι → Type u_2} {E : ι → Type u_3}
  [inst : ∀ (i : ι), Finite (V i)] [inst_1 : ∀ (i : ι), Finite (E i)] (s : Finset ι) (G : (i : ι) → Graph (V i) (E i)),
  (∀ i ∈ s, ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion (G i)) →
    ∀ (v : (i : ι) → ↑(G i).vertexSet) (e : (i : ι) → ↑((G i).deleteVerts {↑(v i)}).edgeSet)
      (b : (i : ι) → Martin.Laurent (Martin.FreeEdge ((G i).deleteVerts {↑(v i)}) (e i))) (k : ι → ℕ)
      (P : ι → RatFunc ℚ),
      (∀ᶠ (n : ℕ) in Filter.atTop,
          ∑ i ∈ s,
              RatFunc.eval (RingHom.id ℚ) (↑n) (P i) *
                Martin.ct (b i * Martin.phiChart ((G i).deleteVerts {↑(v i)}) (e i) ^ (n - k i)) =
            0) →
        ∀ᶠ (n : ℕ) in Filter.atTop,
          ∀ (z : ℕ → ℕ),
            ∑ i ∈ s with ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm ((G i).deleteVerts {↑(v i)}) = z,
                RatFunc.eval (RingHom.id ℚ) (↑n) (P i) *
                  Martin.ct (b i * Martin.phiChart ((G i).deleteVerts {↑(v i)}) (e i) ^ (n - k i)) =
              0
'Martin.martin_chart_grouping_ratFunc' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `factorial_moment_independence`

[源码](../output/Martin/Pure.lean#L72) · [输出](verification/Audit.log#L1053)

```text
@Martin.factorial_moment_independence : ∀ {ι : Type u_1} {D : ι → Type u_2} (s : Finset ι)
  (Φ : (i : ι) → Martin.Laurent (D i)) (d : ι → ℕ) (P : ι → RatFunc ℚ),
  Set.InjOn (fun i => (d i, Martin.moments (Φ i))) ↑s →
    (∀ i ∈ s, ∃ m, 0 < m ∧ Martin.moments (Φ i) m ≠ 0) →
      (∀ᶠ (n : ℕ) in Filter.atTop,
          ∑ i ∈ s, RatFunc.eval (RingHom.id ℚ) (↑n) (P i) * (↑n.factorial ^ d i * Martin.moments (Φ i) n) = 0) →
        ∀ i ∈ s, P i = 0
'Martin.factorial_moment_independence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `martin_rational_relation`

[源码](../output/Martin/Relation.lean#L71) · [输出](verification/Audit.log#L1202)

```text
@Martin.martin_rational_relation : ∀ {ι : Type u_1} {V : ι → Type u_2} {E : ι → Type u_3}
  [inst : ∀ (i : ι), Finite (V i)] [inst_1 : ∀ (i : ι), Finite (E i)] (s : Finset ι) (G : (i : ι) → Graph (V i) (E i)),
  (∀ i ∈ s, ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion (G i)) →
    ∀ (v : (i : ι) → ↑(G i).vertexSet) (P : ι → RatFunc ℚ) (q a : ℕ),
      0 < q →
        ((∀ᶠ (n : ℕ) in Filter.atTop,
            n ≡ a [MOD q] →
              ∑ i ∈ s,
                  RatFunc.eval (RingHom.id ℚ) (↑n) (P i) *
                    ↑(ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm ((G i).deleteVerts {↑(v i)}) n) =
                0) ↔
          ∀ (z : ℕ → ℕ),
            ∑ i ∈ s with ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm ((G i).deleteVerts {↑(v i)}) = z,
                P i =
              0)
'Martin.martin_rational_relation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `martin_independence`

[源码](../output/Martin/Relation.lean#L92) · [输出](verification/Audit.log#L1218)

```text
@Martin.martin_independence : ∀ {ι : Type u_1} {V : ι → Type u_2} {E : ι → Type u_3} [inst : ∀ (i : ι), Finite (V i)]
  [inst_1 : ∀ (i : ι), Finite (E i)] (s : Finset ι) (G : (i : ι) → Graph (V i) (E i)),
  (∀ i ∈ s, ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion (G i)) →
    ∀ (v : (i : ι) → ↑(G i).vertexSet) (P : ι → RatFunc ℚ) (q a : ℕ),
      0 < q →
        (∀ i ∈ s,
            ∀ j ∈ s,
              i ≠ j →
                ∃ r,
                  1 ≤ r ∧
                    ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm ((G i).deleteVerts {↑(v i)}) r ≠
                      ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm ((G j).deleteVerts {↑(v j)}) r) →
          (∀ᶠ (n : ℕ) in Filter.atTop,
              n ≡ a [MOD q] →
                ∑ i ∈ s,
                    RatFunc.eval (RingHom.id ℚ) (↑n) (P i) *
                      ↑(ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm ((G i).deleteVerts {↑(v i)}) n) =
                  0) →
            ∀ i ∈ s, P i = 0
'Martin.martin_independence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `martin_rational_relation_field`

[源码](../output/Martin/Scalar.lean#L115) · [输出](verification/Audit.log#L1570)

```text
@Martin.martin_rational_relation_field : ∀ {K : Type u_1} [inst : Field K] [CharZero K] {ι : Type u_2}
  {V : ι → Type u_3} {E : ι → Type u_4} [inst_2 : ∀ (i : ι), Finite (V i)] [inst_3 : ∀ (i : ι), Finite (E i)]
  (s : Finset ι) (G : (i : ι) → Graph (V i) (E i)),
  (∀ i ∈ s, ResearchAtlas.Atlas0025MartinSequenceCompleteness.IsPrimitiveCompletion (G i)) →
    ∀ (v : (i : ι) → ↑(G i).vertexSet) (P : ι → RatFunc K) (q a : ℕ),
      0 < q →
        ((∀ᶠ (n : ℕ) in Filter.atTop,
            n ≡ a [MOD q] →
              ∑ i ∈ s,
                  RatFunc.eval (RingHom.id K) (↑n) (P i) *
                    ↑(ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm ((G i).deleteVerts {↑(v i)}) n) =
                0) ↔
          ∀ (z : ℕ → ℕ),
            ∑ i ∈ s with ResearchAtlas.Atlas0025MartinSequenceCompleteness.martinTerm ((G i).deleteVerts {↑(v i)}) = z,
                P i =
              0)
'Martin.martin_rational_relation_field' depends on axioms: [propext, Classical.choice, Quot.sound]
```
