# Problem 16. The kernel order for the glued involution

This supplements [the construction in §5](Problem16.md). The new result identifies the order of the test kernels and proves that **every countable collection of invariant maps to diamonds factors through one of the test quotients**. No single invariant map dominates them all. The geometric application uses the results of Scholze indicated below. The Lean theorems prove the assertions about families of maps from profinite spaces.

## The tests

Keep the notation $D=\operatorname{Spa}(C,\mathcal O_C)$, $A$, $P_n$, $\tau$ and $X$ of §5. We index rows and atoms from zero. A compact test is a pair of continuous maps $b,c:T\to A$. Membership in $R_k$ means that $(b,c)$ lifts continuously to $E_k$. Over each pair the lift is unique. For a profinite $T$ this is precisely equality after mapping to the diamond $Y_k=A/E_k$.

On **any quasicompact** $T$, the pair belongs to all $R_k$ if and only if its image lies in the diagonal together with finitely many row graphs. Indeed, choose a moved pair in each active row $n$ and put $k(n)$ just beyond that pair. A lift to $E_k$ meets a distinct discrete summand for each active row. Compactness makes their number finite. Conversely, on the diagonal and on each of finitely many graphs there is a continuous lift, and they agree wherever the graphs meet. These pieces are closed. In particular $b=\mathrm{id}_A,c=\tau$ works pointwise but fails the family test.

This intersection is the orbit kernel on the chart $A$. For the inclusion into the intersection, each test is invariant. For the reverse inclusion use the finite closed incidence spaces with the diagonal and the row graphs. They give a jointly surjective family of profinite spaces. On the diagonal one has equality, and on a single row invariance gives equality. These covers are pro-étale and are v-covers over $D$. The same argument works on any affinoid perfectoid mapping to $A^2$ over $D$, by pulling back the closed profinite pieces. This also proves joint separation of the orbit sheaf by the $Y_k$, since two local lifts to $A$ suffice to check equality.

## Which tests factor through each other?

Write $R_s\subset R_k$ for inclusion on every profinite test. Then
$$
 R_s\subset R_k\quad\Longleftrightarrow\quad
 \{n:s(n)<k(n)\}\text{ is finite}.
$$

For necessity, restrict $(\mathrm{id},\tau)$ to the closed set on which the $s$-arrow has label zero. The $k$-arrow at $m=s(n)$ has label $n+1$ whenever $s(n)<k(n)$. For sufficiency, a compact family of $s$-arrows meets only finitely many nonzero labels. Outside those rows and the finitely many rows with $s(n)<k(n)$, the $k$-label can be taken to be zero. The compact zero-label component of $E_k$ and the remaining finitely many row graphs give the lift by closed pasting. This criterion is equivalent to existence of a map $Y_s\to Y_k$ respecting the maps from $A$, by testing on the individual compact summands of $E_s$.

## Every candidate kernel contains a test kernel

Let $R$ be an invariant equivalence relation on profinite families in $A$, stable under pullback and descent for finite jointly surjective families. Suppose that after some profinite surjection $V\to A$ its pullback to $V^2$ is represented on these tests by a locally compact Hausdorff totally disconnected space $L$, with a continuous injection $L\to V^2$. This injection need not induce the subspace topology.

Choose a compact neighbourhood $N$ of the image of $V\times_A V$ in $L$. For each $n$ the compact pullback of the graph on $P_n$ maps to $L$. All lifts of the fixed point lie in the interior of $N$. Project the complement of the inverse image of that interior to $P_n$. Its image is closed and misses the fixed point, hence finite. Choosing $k(n)$ beyond the image shows that the single compact family $N$ maps onto a set containing the diagonal and **both orientations of every tail** starting at $k(n)$.

A compact family in $E_k$ therefore has endpoints in the union of the image of $N$ and finitely many row graphs. The closed incidence spaces with these profinite parameter spaces cover the test. Descent gives $R_k\subset R$. In particular, the tests are coinitial. No candidate is least, since $R_{k+1}$ is strictly smaller than $R_k$. For a sequence $R^{(i)}$ of candidates, choose $R_{k_i}\subset R^{(i)}$ and take $k(n)=\max_{i\le n} k_i(n)$. Then $R_k\subset R^{(i)}$ for all $i$.

This also identifies two cardinal invariants of the example. The least size of a family of kernels with no common covered lower bound is the **bounding number** $\mathfrak b$, the minimum size of a family in $\mathbf N^{\mathbf N}$ with no eventual upper bound. Indeed an unbounded family of thresholds works by the order formula and coinitiality, and for fewer kernels one may first refine each by a test and then bound the chosen thresholds. The least size of a coinitial family is the **dominating number** $\mathfrak d$, the least size of an eventually dominating family. Such a family yields coinitial tests. Conversely, refining a coinitial family by tests gives a dominating family of thresholds. These cardinal consequences use no additional set-theoretic hypothesis.

## Passage to diamonds

Here is the reduction needed to apply this calculation. For an arbitrary invariant map $X\to Y$ one can first replace $Y$ by $Y\times D$ and retain the structural map to $D$. For an absolute categorical quotient, its unique map to $D$ already gives the structure map. A diamond presentation of $Y$ permits the map from $A$ to lift after a profinite surjection $V\to A$ by refining the pullback of the atlas by finitely many affinoid pro-étale spaces. We use the equivalence over the rank-one algebraically closed point $D$ in [Scholze, *Étale cohomology of diamonds*](https://www.math.uni-bonn.de/people/scholze/EtCohDiamonds.pdf), Lemma 7.19 and Corollary 7.22.

For such a lift to the presenting perfectoid space $U$, the kernel $L=V\times_Y V$ is perfectoid. Indeed it is the pullback of the perfectoid relation $U\times_Y U$ along $V^2\to U\times_D U$, with squares over $D$ (Proposition 11.3). The map $L\to V^2$ is a monomorphism. On each affinoid open of $L$ it is a quasicompact injection into a profinite perfectoid, so Corollary 10.6 and Corollary 7.22 identify this open with a closed profinite subset of $V^2$. Thus $L$ is pro-étale over $D$. Its underlying space is locally profinite and Hausdorff, since its points are $D$-points and the monomorphism separates them. The same equivalence identifies its profinite test maps with continuous lifts. This gives exactly the presentation hypothesis. Invariance and descent follow by restriction to profinite tests.

Consequently every invariant map $X\to Y$ factors uniquely through some $Y_k$, and for countably many maps the same $k$ works. Indeed each compact summand of $E_k$ is itself a profinite test, so its two maps to $Y$ agree. Descent along $A\to Y_k$ gives the factorization, and restriction to both charts recovers the given map. A categorical quotient would have a kernel contained in all $R_k$, which the compact-family argument excludes. Neither sheaf quotient can therefore be a diamond.

## Scope of the Lean proof

[SixteenAdvance.lean](../../LocalPerfectoid/SixteenAdvance.lean) proves the following results in the namespace `ScottishSixteen`.

| Declaration | Conclusion |
| --- | --- |
| `tests_iff_finiteRows`, `flip_not_all_tests` | Exact intersection for quasicompact tests and failure of pointwise detection |
| `Family.finiteRows_invariant`, `Family.finiteRows_sub` | Least invariant relation under pullback and finite-cover descent |
| `Family.finiteRows_not_covered`, `Family.no_least` | No presentation after a cover for this intersection, and no least presentable invariant relation |
| `Family.tests_coinitial` | Every candidate contains a test kernel |
| `Family.test_sub_iff`, `Family.comparison_iff` | Eventual domination and existence of continuous comparison maps |
| `Family.common_bound_iff`, `Family.countable_refinement` | Exact criterion for a covered lower bound of any family of tests, and a common test refinement of any countable sequence of candidates |

The family statements use profinite spaces in `Type 0`. The cardinal consequences follow in prose from the order calculation. The arguments identifying these families with restrictions of diamonds, producing the atlas refinement and descending along the effective quotient $A\to Y_k$ are mathematical proofs outside Lean. No classification of general finite diamond actions is asserted by these Lean theorems.
