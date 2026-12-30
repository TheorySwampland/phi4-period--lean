# Lucas linear independence of graph period families

Research date: 2026-11-15. Distinct pure constant-term sequences of integer Laurent polynomials are linearly independent over \(\mathbb Q(n)\), apart from a precisely stated sequence supported only at zero. A factorial-separation argument extends this to distinct raw Martin sequences across all graph sizes. These discrete statements use elementary congruences and the supplied Martin coefficient formula. Applying them to meromorphic graph period families additionally uses the proposed [negative-integer interpolation](https://github.com/TheorySwampland/phi4-period/blob/main/research/martin-sequence-completeness/work/mellin-converse.md), whose independent review remains pending. The result constrains a full meromorphic identity; it does not establish linear independence of the numerical physical periods.

## Weak Lucas congruence

Let \(L_i\) be finitely many integer Laurent polynomials, possibly in different numbers of variables, and put

\[
a_i(n)=\operatorname{CT}L_i^n,\qquad n\geq0.
\]

Every sequence has \(a_i(0)=1\). For fixed nonnegative integers \(l,m\), Frobenius gives

\[
L_i(x)^{lp+m}\equiv L_i(x^p)^lL_i(x)^m\pmod p.
\]

The support of each fixed \(L_i^m\) is bounded. For all sufficiently large primes \(p\), its only exponent vector divisible coordinatewise by \(p\) is zero. Taking constant terms proves

\[
\boxed{a_i(lp+m)\equiv a_i(l)a_i(m)\pmod p.}
\tag{1}
\]

The prime bound may depend on \(m\) and the finite family, which is sufficient below. Unlike the stronger cube-support graph congruence, (1) does not assert a uniform digit range for all \(m<p\).

There is one exceptional sequence on positive indices:

\[
\delta_0=(1,0,0,\ldots).
\]

Every other sequence \(a_i\) has infinitely many nonzero positive-index terms. Indeed, if \(a_i(l)\ne0\) for some \(l\geq1\), then \(a_i(lp)\equiv a_i(l)\pmod p\), so \(a_i(lp)\ne0\) for infinitely many primes not dividing that fixed nonzero integer.

## Constant coefficient independence

**Proposition.** Distinct sequences \(a_i\) are \(\mathbb Q\)-linearly independent on \(n\geq0\). After excluding \(\delta_0\), they are also linearly independent on the positive indices and on every sufficiently large tail.

**Proof.** First consider a relation on all nonnegative indices. Choose one of minimal nonempty support,

\[
\sum_{i=1}^t c_i a_i(n)=0,
\qquad c_i\in\mathbb Z\setminus\{0\}.
\tag{2}
\]

A one-term relation is impossible because \(a_i(0)=1\). For fixed \(l,m\), reduce (2) at \(n=lp+m\) modulo every sufficiently large prime. Equation (1) shows that the fixed integer

\[
\sum_i c_i a_i(l)a_i(m)
\]

is divisible by infinitely many primes, and therefore is zero. Subtract \(a_1(m)\) times (2) at index \(l\). This gives the shorter relation

\[
\sum_{i=2}^t c_i\bigl(a_i(m)-a_1(m)\bigr)a_i(l)=0
\qquad\text{for every }l.
\]

Minimality forces every coefficient to vanish. As \(m\) is arbitrary, all sequences in the support equal \(a_1\), contrary to their distinctness.

The same argument works on positive indices when \(\delta_0\) is excluded: no sequence is then identically zero on that domain, so a one-term relation is again impossible. Finally, an eventual constant relation extends to every positive index \(l\): evaluate it at \(n=lp\), use (1) with \(m=0\), and let \(p\) range over arbitrarily large primes. The positive-index result finishes the proof. ∎

## Rational coefficient independence

**Theorem.** Let \(a_1,\ldots,a_t\) be distinct non-\(\delta_0\) sequences of the stated form. If

\[
\sum_i P_i(n)a_i(n)=0
\tag{3}
\]

for every sufficiently large integer \(n\), with \(P_i\in\mathbb Q[n]\), then every \(P_i=0\). Equivalently, the sequences are linearly independent over \(\mathbb Q(n)\) in the ring of sequences modulo eventual equality.

**Proof.** Clear the coefficient denominators. Fix \(l,m\geq1\), evaluate (3) at \(n=lp+m\), and reduce modulo sufficiently large primes. Since \(P_i(lp+m)\equiv P_i(m)\pmod p\), equation (1) yields

\[
\sum_i P_i(m)a_i(m)a_i(l)=0.
\tag{4}
\]

The equality is exact because its left side is a fixed integer divisible by infinitely many primes. For each fixed \(m\), constant-coefficient independence on positive indices forces

\[
P_i(m)a_i(m)=0\qquad\text{for every }i.
\]

Each \(a_i\) has infinitely many nonzero terms, so \(P_i\) has infinitely many roots and vanishes identically. Rational-function coefficients reduce to the polynomial case by clearing their common denominator; its finitely many integer poles are irrelevant to eventual equality. ∎

For an arbitrary finite family, group identical sequences first. An eventual relation consists exactly of coefficient cancellation within each non-\(\delta_0\) class. The \(\delta_0\) class is invisible on every positive tail. This exception never occurs for the primitive graph sequences below, whose coefficients are positive at every index.

## Factorial separation across size

**Theorem.** Let \((m_i,a_i)\) be finitely many distinct pairs, where \(m_i\) are nonnegative integers and \(a_i\) are non-\(\delta_0\) integer Laurent constant-term sequences. Then

\[
b_i(n)=(n!)^{m_i}a_i(n)
\]

are eventually linearly independent over \(\mathbb Q(n)\).

**Proof.** Suppose, after clearing denominators, that

\[
\sum_i P_i(n)(n!)^{m_i}a_i(n)=0
\tag{5}
\]

eventually, with integer polynomials not all zero. Terms with identical pairs have already been grouped. Let \(m_0\) be the smallest \(m_i\) with nonzero \(P_i\), and put

\[
t=\min_{m_i=m_0}\operatorname{ord}_{n=0}P_i(n),
\qquad D=\max_i\deg P_i.
\]

Choose any fixed integer \(l>D\). For arbitrarily large primes \(p>l\), evaluate (5) at \(n=lp\). Since \(lp<p^2\),

\[
v_p((lp)!)=l,
\qquad
\frac{(lp)!}{p^l}\equiv(-1)^l l!\pmod p.
\tag{6}
\]

Divide the relation by \(p^{lm_0+t}\). All terms remain \(p\)-integral. Every term with \(m_i>m_0\) vanishes modulo \(p\), because its extra factorial valuation is at least \(l>t\). Terms with \(m_i=m_0\) and polynomial order greater than \(t\) also vanish.

For the remaining set

\[
I_0=\{i:m_i=m_0,\ \operatorname{ord}_0P_i=t\},
\]

write \(P_i(n)=c_i n^t+O(n^{t+1})\), where \(c_i\ne0\). Using (1) and (6), the reduced relation is

\[
l^t\bigl((-1)^l l!\bigr)^{m_0}
\sum_{i\in I_0}c_i a_i(l)\equiv0\pmod p.
\]

The displayed common factor is nonzero modulo sufficiently large \(p\). Infinitely many such primes imply the exact identity

\[
\sum_{i\in I_0}c_i a_i(l)=0
\qquad(l>D).
\]

Within the fixed size \(m_0\), the sequences are distinct because the pairs were grouped. This contradicts eventual constant-coefficient independence. ∎

The proof isolates the smallest factorial exponent, not the largest asymptotic growth. It therefore needs no saddle estimate or nonvanishing of every term at every index.

## Raw Martin sequence

For a primitive completed four-regular graph \(G\), set \(m_G=2|V(G)|-4\) and use the source normalization

\[
M_G(r):=M(G^{[r]})
=\frac{(r!)^{m_G}}{(2r)!}\,a_G(r),
\qquad
a_G(r)=\operatorname{CT}
\left(\frac{\Psi_{G\setminus v}(x,1)^2}{\prod_e x_e}\right)^r.
\tag{7}
\]

The coefficients \(a_G(r)\) are positive, so the exceptional sequence is absent. Equality of raw Martin sequences determines the graph size by [size recovery](https://github.com/TheorySwampland/phi4-period/blob/main/research/martin-sequence-completeness/work/sequence-structure.md), then determines \(a_G\) through (7). Conversely, the pair \((m_G,a_G)\) determines the raw sequence.

**Corollary.** Distinct full Martin sequences of primitive completed four-regular graphs are eventually \(\mathbb Q(r)\)-linearly independent, even across different graph sizes.

Multiply a proposed relation by the common factor \((2r)!\) and apply factorial separation. The result is discrete and uses neither the proposed Mellin-pole theorem nor a scalar Gamma certificate. It applies to a cofinite relation, not just one required from index one onward.

## Meromorphic period family

Define the normalized homogeneous family

\[
J_G(s)=\frac{\Gamma(2s)}{\Gamma(s)^{m_G}}I_G(s).
\]

The proposed [interpolation theorem](https://github.com/TheorySwampland/phi4-period/blob/main/research/martin-sequence-completeness/work/mellin-converse.md) states that \(J_G\) is holomorphic at every nonpositive integer and

\[
J_G(-r)=\frac{\mathcal H_G}{2}M_G(r),\qquad
\mathcal H_G>0.
\tag{8}
\]

The Hepp constants \(\mathcal H_G\) are rational. One direct reason is the [tropical integral representation](https://github.com/TheorySwampland/phi4-period/blob/main/research/martin-sequence-completeness/work/graph-bridge.md): its support function is rational piecewise linear and coercive. Triangulate its rational polyhedral fan into simplicial cones with rational generators \(v_1,\ldots,v_d\). The integral over such a cone is

\[
\frac{|\det(v_1,\ldots,v_d)|}
{\sigma(v_1)\cdots\sigma(v_d)}\in\mathbb Q,
\]

and the finite sum is positive rational.

**Theorem, conditional on (8).** Choose one representative from each of finitely many distinct full Martin classes. Their functions \(J_G(s)\) are linearly independent over \(\mathbb Q(s)\).

**Proof.** Suppose a genuine meromorphic relation exists. Clear coefficient denominators to write

\[
\sum_i P_i(s)J_{G_i}(s)=0,
\qquad P_i\in\mathbb Q[s].
\tag{9}
\]

Meromorphic continuation and (8) permit evaluation at \(s=-r\), yielding

\[
\sum_i\mathcal H_{G_i}P_i(-r)M_{G_i}(r)=0
\qquad(r\geq1).
\]

The coefficients are rational polynomials, and the raw Martin sequences belong to distinct classes. Their discrete independence forces every \(\mathcal H_{G_i}P_i=0\), hence every \(P_i=0\). ∎

The existing proposed recovery equivalence identifies the full \(J\) families within each full Martin class. With that additional result, all rational-function meromorphic relations among an arbitrary finite graph list are precisely coefficient cancellations within those classes. Without invoking recovery, the representative-family independence theorem above already follows from (8).

## Coefficient-field strengthening

The discrete independence results also hold over \(\mathbb C(n)\). To see this, fix any degree bound for a polynomial relation. Its unknown coefficients satisfy an infinite linear system with rational entries and finitely many columns. The row rank is attained by a finite subset of rows. A nonzero complex kernel would therefore contain a nonzero rational vector, contradicting the proved rational-coefficient result.

Applying this observation to the raw Martin sequences strengthens (9) to independence over \(\mathbb C(s)\). For this stronger deduction, the interpolation constants in (8) need only be nonzero; their rationality is unnecessary. The rational-field statement remains the one needed for rational-dimensional graph identities.

## Unit and scope

The doubled-triangle unit is included when the graph domain includes that completed multigraph. It has

\[
m=2,\qquad a(r)=\binom{2r}{r},\qquad
M(r)=1,\qquad J(s)=1,\qquad\mathcal H=2.
\]

Its constant-term sequence is not \(\delta_0\). Thus the conclusions include relations involving a constant term or the empty product represented by this unit.

The results concern pure sequences \(\operatorname{CT}L^n\), not arbitrary weighted constant terms \(\operatorname{CT}(Q L^n)\), arbitrary rational diagonals, shifted sequences \(a(n+k)\), or derivatives of period families. They do not contradict ordinary recurrences involving shifts in the index.

For the analytic theorem, (9) must be an established meromorphic identity. A relation at the single physical point \(s=1\) is not excluded. A relation known only at positive integer dimensions, particularly across different endpoint sizes and Schwinger normalizations, has not been promoted to (9) in this note. Proving such a transfer requires a separate argument. The theorem therefore excludes nontrivial all-dimensional rational additive identities among distinct uniform primitive endpoint classes, while leaving the original numerical-period converse unresolved.

## Limit of single evaluation

There is an exact nongraph example showing why the single physical value remains a separate issue. For \(t>0\), let

\[
F_t(x)=\frac{(x+1)(x+t)}x,
\qquad
I_t(1)=\int_0^\infty\frac{dx}{(x+1)(x+t)}
=\frac{\log t}{t-1}.
\]

Take \(L_1=3F_2\) and \(L_2=2F_4\). Both have positive integer coefficients, support \(\{-1,0,1\}\), full exponent-difference lattice, and coercive logarithm. Nevertheless,

\[
\int_0^\infty L_1(x)^{-1}\frac{dx}{x}
=\frac{\log2}{3}
=\int_0^\infty L_2(x)^{-1}\frac{dx}{x},
\qquad
\operatorname{CT}L_1=9\ne10=\operatorname{CT}L_2.
\]

Thus cube support, Lucas congruences, and functional independence do not make a single Mellin evaluation injective for general Laurent polynomials. These two polynomials are not graph polynomials and do not constitute admissible graph counterexamples.
