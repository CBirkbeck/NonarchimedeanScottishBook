# Problem 25. Testing a stationary affinoid tower

Let $A$ be a nonzero reduced strict affinoid over a perfectoid field $K$ of residue characteristic $p$. Let $f:A\to A$ be a finite injective $K$-algebra homomorphism. Flatness is unnecessary for the results here. Use $A^\circ$ as plus ring. Write $B$ for the separated completion of the stationary colimit with the topology given by the union of the power-bounded subrings.

## A fixed precision for all reduced strict affinoids

Choose $w\in A^\circ$ a topologically nilpotent unit fixed by $f$ with $w^p\mid p$ in $A^\circ$. Such a scalar exists over a perfectoid field. The following are equivalent.

1. There is a perfectoid affinoid tilde-limit with dense union of the images of finite-stage global sections, in the sense of [AffinoidLimit](../LocalPerfectoid/Questions/Q25/TwentyFiveAffinoid.lean).
2. $B$ is perfectoid at $p$.
3. For every $a\in A^\circ$ there are $n\ge0$ and $b\in A^\circ$ with $f^n(a)-b^p\in w^p A^\circ$.

[Stationary.lean](../LocalPerfectoid/Questions/Q25/Stationary.lean) proves the topology and spectrum assertions. A finite injective affinoid morphism on rings is a closed embedding. The [completion theorem](../LocalPerfectoid/Questions/Q18/Analytic.lean) from Problem 18 applies. It gives a uniform ring with closed embeddings of the levels, dense union and a homeomorphism of the full adic spectrum with the space of paths. Every rational open descends.

[Paths.lean](../LocalPerfectoid/Questions/Q25/Paths.lean) deals with necessity for a possibly different affinoid limit $C$ with arbitrary plus ring. Write $i_n:A\to B$ and $j_n:A\to C$ for the two systems of maps. If $j_n(a)$ is power-bounded, then $j_n(w a^m)$ is topologically nilpotent for every $m$. It belongs to $C^+$. Given any valuation on $\operatorname{Spa}(B,B^\circ)$, realize its path in $\operatorname{Spa}(C,C^+)$. The valuation of $i_n(w a^m)$ is therefore at most one. The valuative criterion for the open integrally closed subring $B^\circ$ gives $i_n(w a^m)\in B^\circ$. The powers of $i_n(a)$ lie in the bounded set $i_n(w)^{-1}B^\circ$, so $a$ is power-bounded by the closed embedding property.

We can now apply the [fixed-precision argument](../LocalPerfectoid/Questions/Q25/TwentyFiveAnalytic.lean) to either presentation. Approximate a root in the completed ring by a member of some finite level and reflect divisibility at that level. Conversely, approximate a bounded element by a bounded element at a finite level, then pull back to a level admitting the required root. In the perfectoid case stable uniformity supplies sheafiness of the canonical model. The third condition gives no uniform bound on $n$.

## A bounded test on the canonical reduction

Put $D=A^\circ/A^{\circ\circ}$ and let $\sigma$ be the endomorphism induced by $f$. For each minimal prime $q$ set
$$
   L_q=\operatorname{Frac}(D/q),\qquad
   e_q=\log_p [L_q:L_q^p],\qquad
   N=\#\operatorname{Min}(D)\cdot\max_q e_q .
$$

The following condition is necessary in the preceding theorem.
$$
  \text{For every }q\in\operatorname{Min}(D)\text{ and }a\in D,\quad
  \sigma^N(a)\bmod q\in L_q^p .
$$
It is also sufficient when a finite-variable unit Tate algebra maps to $A$ surjectively on power-bounded elements. This is the only distinguished presentation property used here. The test itself refers only to $D$ and $\sigma$. The exponents allow permuted components and include $N=0$.

The proof uses Tau Ceti's finite generation and Nagata theorems for the canonical reduction. [Generic.lean](../LocalPerfectoid/Questions/Q25/Generic.lean) constructs the faithful map to $\prod L_q$ and proves finiteness of its integral closure. Injectivity of $\sigma$ follows from strictness of $f$. Choose a prime over each minimal prime under $\sigma$, then take a minimal prime inside it. The contraction is still the given minimal prime. Finiteness makes the resulting map a permutation, so the fraction maps together give an injective endomorphism of the product.

[Degree.lean](../LocalPerfectoid/Questions/Q25/Degree.lean) proves that every $[L_q:L_q^p]$ is a finite power of $p$. The extension is purely inseparable and essentially of finite type since the perfect constant field lands in $L_q^p$. The Nagata property of a field makes its integral closure finite, and here that closure is the entire field $L_q$. The [permutation theorem](../LocalPerfectoid/Questions/Q25/Permutation.lean) gives the equivalence of the displayed condition with surjectivity of Frobenius on the stationary colimit of $D$. A bounded purely inseparable height in the simultaneous normalization handles compatibility of rational roots across component intersections.

[Necessary.lean](../LocalPerfectoid/Questions/Q25/Necessary.lean) reduces the fixed-precision condition modulo topologically nilpotent elements. For the converse, [Affinoid.lean](../LocalPerfectoid/Questions/Q25/Affinoid.lean) uses a distinguished quotient. Lifting the finitely many coordinate roots gives finitely many errors of spectral seminorm strictly less than one. A common scalar $w$ can be chosen with $|w|^p$ at least all these seminorms. The quotient on power-bounded elements transfers generation modulo $w^p$ from the integral Tate algebra. Scalar Frobenius surjectivity at that precision completes the proof.

## Scope

The [original boundary argument](https://github.com/CBirkbeck/NonarchimedeanScottishBook/blob/64e11e0b3169ff7e26139a4111f6385aff1c42cc/notes/Problem25Boundary.md) proposes a geometric criterion after finite scalar extension. The statements above use the original field. Sufficiency of the bounded test without the specified quotient, comparison after scalar extension, reduction to the eventual image for arbitrary endomorphisms and passage from only local density on a general rigid-space limit remain separate issues.
