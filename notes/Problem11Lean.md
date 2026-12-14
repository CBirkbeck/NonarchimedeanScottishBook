# Problem 11. An open immersion lost under extension of scalars

**Answer.** No, in classical rigid geometry. There is an admissible open of the closed bidisc over $\mathbf Q_2$ whose inclusion ceases to be an open immersion after extension of the ground field. Both spaces are separated.

We use classical points, meaning maximal ideals of strict affinoid algebras. The distinction matters. An affinoid test map over the larger field can have all its classical points in the extended chart images and still admit no finite subcover by them.

## 1. The field and the domains

Put $k=\mathbf Q_2$. Choose $0<r<1$ such that $r^m\notin |k^\times|$ for every positive integer $m$. Take $L$ to be the completion of $k(t)$ for the Gauss absolute value of radius $r$ and put $y=t\in L$. Then $|y|=r$ and the residue field of $L$ is $\mathbf F_2$.

Indeed, each nonzero polynomial has a unique dominant monomial. Two polynomials with the same positive norm must have their dominant terms in the same degree. Their leading contributions cancel on subtraction because the residue field of $k$ is $\mathbf F_2$. Thus any rational function of norm one differs from $1$ by an element of norm less than one. Approximation gives the same assertion in the completion.

Choose nested intervals $[a_n,b_n]$ with $0<a_n<r<b_n$, whose intersection is $\{r\}$ and whose endpoints belong to $2^{\mathbf Q}$. In $X=\operatorname{Sp} k\langle Y,Z\rangle$ put
$$
 F_n=YZ\prod_{i=1}^{n}(Z^i-1),\qquad
 U_n=\{a_n\le |Y|\le b_n,\ |F_n|\le a_n\},
 \qquad n\ge 0.
$$
These are strict Laurent domains. For instance if $a_n^m=|c|$, we can impose the first and third inequalities using $Y^m/c$ and $F_n^m/c$. On the bidisc,
$$
 |Y|\ge |F_0|\ge |F_1|\ge\cdots .
$$

Let $U$ be the union of these domains on classical points. We must show that for **every** morphism from a strict affinoid into $X$ with classical image contained in $U$, finitely many of the $U_n$ cover the image. This is the admissibility test of [Conrad, *Several approaches to non-archimedean geometry*, Definition 2.2.6](https://archive.math.arizona.edu/swc/aws/2007/ConradNotes11Mar.pdf#page=14). We will also need the necessity of this test for the given atlas to present an open immersion.

## 2. The affinoid test over the smaller field

Let $V=\operatorname{Sp} B\to X$ be such a map. Use the same symbols for the pulled-back functions. Let $W_n$ be the union of the inverse images of $U_0,\ldots,U_n$. For $f\in B$ let $\rho(f)$ denote its supremum seminorm on $V$.

**Stabilisation of maximum loci.** There is an $N$ with the following property for every $f$ of positive supremum. If its maximum locus is contained in some $W_j$, then it is contained in $W_N$.

Indeed, in $B^\circ$ consider the increasing family of ideals
$$
 I_n=\{g\in B^\circ: |g(x)|<1\ \text{for every } x\notin W_n\}.
$$
They contain $B^{\circ\circ}$. The canonical reduction is noetherian by Grauert–Remmert finiteness, so the ideals stabilise at some $N$. For any $f$ of positive supremum a positive power of $\rho(f)$ belongs to $|k^\times|$. Choose $c\in k^\times$ and $m>0$ with $\rho(cf^m)=1$. Membership of $cf^m$ in $I_n$ expresses exactly the required containment of the maximum locus of $f$. This argument also works for nonreduced test algebras.

**Apply this to $F_N$.** Write $s=\rho(F_N)$. We have $s\ne r$, since $r$ is outside the divisible closure of the value group.

If $s<r$, choose $M\ge N$ with $s<a_M$. Every point first covered at an index $j>M$ would have $|Y|\in [a_M,b_M]$ and $|F_M|\le |F_N|\le s<a_M$. It is already covered at $M$.

If $s>r$, choose $M$ with $b_M<s$. Outside $W_M$ a later domain must contain the point, hence $|F_N|\le |Y|\le b_M<s$. Thus the maximum locus of $F_N$ is contained in $W_M$, so also in $W_N$. But on $W_N$ there is some $j\le N$ with $|F_N|\le |F_j|\le a_j<r$. This contradicts attainment of the positive maximum.

Consequently $U$ is an admissible open, covered admissibly by the $U_n$. The source is separated since it is open in a separated space. One can also check the diagonal directly. For any two charts their full intersection maps as a closed immersion into their product by pulling back the diagonal of the bidisc. The Lean proof verifies the surjectivity on coordinate rings.

## 3. The new disc over the larger field

Form the scalar extension by gluing the scalar-extended charts along the extended intersections, as in [Conrad, *Irreducible components of rigid spaces*, §3.1](https://math.stanford.edu/~conrad/papers/irredpaper.pdf#page=18). In the extended bidisc test the map from the closed unit disc given by
$$
 Y=y,\qquad Z=Z.
$$
All classical points of this disc lie in the extended chart images. Each has residue field finite over $L$ and therefore finite residue field for its valuation. If $|Z|<1$ then $|F_0|<r$. If $|Z|=1$ then the residue of $Z$ has finite multiplicative order, say $i$, and $|F_i|<r$. In both cases the inequalities $a_n\uparrow r$ and $|F_n|\downarrow$ give membership in some chart.

No finite initial segment covers the disc. For every $N$ the Gauss norm of
$$
 yZ\prod_{i=1}^{N}(Z^i-1)
$$
is $r$. At a classical point attaining this maximum, every $|F_j|$ with $j\le N$ is at least $r>a_j$. This point escapes all those charts.

If the extended inclusion were an open immersion, its admissible open image would contain the entire classical image of the test disc. The disc map would factor through it. Pulling back the admissible cover of the extended source by its charts would give a finite subcover of the disc, a contradiction. This excludes **every** possible admissible open image, even one defined by a different cover.

## 4. Scope of the formal proof

[ElevenAtlas](../LocalPerfectoid/Questions/Q11/ElevenAtlas.lean) describes the union glued along full intersections by local analytic lifts on finite affinoid covers. Lifts are unique on each piece and agree on overlaps. The theorem identifying open immersion with the affinoid test allows an arbitrary admissible open image, with no restriction on the cardinality or type of its witnessing cover.

[ElevenMain](../LocalPerfectoid/Questions/Q11/ElevenMain.lean) checks the closed diagonals, the mapping property of scalar extension on the bidisc, charts and overlaps, and compatibility with restrictions, as well as the positive and negative tests. The formal language is that of separated Laurent atlases and their functors on strict affinoids. The identification of this presentation with the usual glued classical rigid spaces uses the standard gluing description explained above. No comparison functor to a separately implemented general category of classical rigid spaces is claimed.
