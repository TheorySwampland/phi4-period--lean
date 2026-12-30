1. **Recover graph size.** If \(G\) has \(n\) vertices, its raw Martin sequence satisfies

    \[
    \lim_{r\to\infty}\frac{\log M(G^{[r]})}{r\log r}=2n-6.
    \]

    Thus equal sequences force equal \(n\). With \(m=2n-4\), the known Panzer–Yeats formula then converts the raw sequence to

    \[
    a_r=\frac{(2r)!}{(r!)^m}M(G^{[r]})
    =[x_1^r\cdots x_m^r]\Psi_{G\setminus v}^{2r}.
    \]

2. **Express both objects using one Laurent polynomial.** Set \(d=m-1\) and

    \[
    F_H(x)=\frac{\Psi_H(x_1,\ldots,x_d,1)^2}{x_1\cdots x_d}.
    \]

    Then \(a_r=\operatorname{CT}F_H^r\) and \(P(H)=\int_{\mathbb R^d}F_H(e^y)^{-1}dy\). Period convergence forces the origin into the interior of the Newton polytope. The connected cycle matroid of \(H\) supplies a full exponent-difference lattice. These facts give a unique nondegenerate positive minimum and a unique torus saddle of maximal modulus.

## Sequence linear independence

An elementary [Lucas independence theorem](https://github.com/TheorySwampland/phi4-period/blob/main/research/martin-sequence-completeness/work/lucas-linear-independence.md) now goes beyond pairwise equality. For any fixed \(l,m\), integer Laurent constant terms satisfy

\[
a(lp+m)\equiv a(l)a(m)\pmod p
\]

for all sufficiently large primes. Reducing a minimal constant linear relation at these indices forces every sequence in its support to be identical. Reducing polynomial-coefficient relations in the same way proves independence over \(\mathbb Q(r)\), provided each sequence has infinitely many nonzero terms. Graph sequences are positive at every index, so the exceptional sequence supported only at zero is absent.

The factorial normalization does not weaken the result across graph sizes. In a relation among \((r!)^{m_i}a_i(r)\), evaluate at \(r=lp\) and divide by the smallest power of \(p\). For fixed \(l\) larger than every coefficient degree, the smallest \(m_i\) group separates from the others. This contradicts the constant-coefficient independence. Consequently **distinct raw Martin sequences are linearly independent over \(\mathbb Q(r)\), even on an eventual tail and across different graph sizes**. This discrete result uses the source coefficient formula and elementary congruences, not the proposed Mellin-pole theorem.
