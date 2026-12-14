# A single affinoid example for Scottish Book Problems 34 and 40

Let $p$ be any odd prime. There is a morphism $Y\to X$ of affinoid adic spaces in characteristic $p$ with the following properties.

* The base $X$ is affinoid perfectoid. The total space $Y$ is stably uniform, and its ring of sections on every open is uniform.
* Every completed fibre $Y_x$ is affinoid perfectoid, including the fibres over higher-rank points. The space $Y$ admits no perfectoid atlas.
* Take $Y_n=Y$ at every stage, with all transitions equal to the identity. Each fibre tower has a perfectoid tilde-limit. The tower over $X$ has no perfectoid tilde-limit.

This gives negative answers to [Problem 34](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_34) and [Problem 40](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_40) with the following convention for a point. For $x\in X$ we take
$$
Y_x=Y\times_X\operatorname{Spa}(H(x),H(x)^+),
$$
where $H(x)$ is the completed residue field and $H(x)^+$ is the valuation ring of the extended valuation at $x$. The square is a pullback in adic spaces. The use of the actual valuation ring retains the higher-rank data. The theorem also establishes that every completed residue field of $Y$ is perfectoid.

The proposer's comment on Problem 34 asserts an affirmative answer with affinoid perfectoid base, affinoid uniform source and affinoid perfectoid fibres. The example satisfies all three hypotheses with this convention for the fibres, so it contradicts that assertion as written. The structure map comes from an inclusion of complete Gauss algebras with infinitely many allowed exponents. The proof uses no finiteness condition on the structure map. For Problem 40 the transitions are identities, hence even finite étale. The conclusion concerns the general question and leaves the motivating family of multiplication maps on abelian varieties for separate study.

## The three rings

Take a perfect nontrivially valued ultrametric field $K$ of characteristic $p$. In Lean one can take the algebraic closure of $\mathbb F_p((u))$ with the extended norm. All the following algebras include completion of the coefficients. Put $G=\mathbb Z[1/p]$, use $U$ for the exponent coordinate, and write $T=U^2$. Define
$$
M=(2G)_{\geq 0}\ \cup\ \{q\in G:q>1\}.
$$
Inside a complete valued field containing the Gauss group algebra on rational exponents, form the closures
$$
 A=K\langle U^q:q\in (2G)_{\geq0}\rangle,\quad
 B=K\langle U^q:q\in M\rangle,\quad
 D=K\langle U^q:q\in G_{\geq0}\rangle .
$$
The Gauss norm of a finite sum is the largest coefficient norm. It is multiplicative, as is seen by clearing denominators and using the polynomial Gauss norm. Each ring is a complete uniform Tate domain with unit ball equal to its ring of power-bounded elements. The inclusions $A\subset B\subset D$ are isometries.

Frobenius on $A$ and on $D$ is bijective. On finite sums one takes roots of the coefficients and divides the exponents by $p$. The identity $\|a^p-b^p\|=\|a-b\|^p$ gives the extension to the completion. The characteristic-$p$ criterion gives perfectoidness. Also
$$
 TD\subset B,\qquad TD^\circ\subset B^\circ
$$
since shifting any nonnegative exponent by $2$ lands in $M$.

Oddness of $p$ gives $1\notin 2G$. Every element of $B$ has coefficient zero at exponent $1$, by continuity of coefficient extraction. Thus $U\notin B$. Yet $T,TU,U^p$ all belong to $B$, and
$$
 (TU)^p=T^p U^p.
$$
In a perfect characteristic-$p$ target the root $y$ of the image of $U^p$ must satisfy $Ty=TU$, by injectivity of Frobenius. In $B$ this is impossible by cancellation in $D$. This one equation will also obstruct density on every candidate limit.

## Stable uniformity

Here is the algebraic estimate used before completion. Fix rational data with denominator $s$ and finite list of numerators $f_i$. Put $C$ equal to the completed rational localisation of $B$. If $T$ becomes a unit in $C$, the coefficient map extends continuously to $D$ by sending $d$ to the image of $Td$ divided by the image of $T$. Multiplication is respected by cancellation. The completed rational localisation of $D$ with the same data now maps back to $C$, since the denominator is a unit and the prescribed fractions are power-bounded there. The two rational localisations are isomorphic by uniqueness on the dense algebraic localisations and the formula for the extension on $D$. This case gives a perfectoid chart.

Suppose $T$ is a nonunit in $C$, so $s\ne0$. Let $J=\sqrt{TB}$. Each positive monomial of $B$ lies in $J$ since some power has exponent greater than $3$. Consequently each $b\in B$ can be written modulo $J$ as $c+e$ with $c\in K$ and $e\in B$ of arbitrarily small norm, by finite approximation. No member of $J$ becomes a unit in $C$.

First choose the approximation to $s$ with $\|e\|<\delta$, where $\delta>0$ is small enough that any element of norm below $\delta$ divided by $s$ becomes topologically nilpotent in $C$. Then $|c|\geq\delta$, since otherwise $s-c-e\in J$ would become a unit. Thus $c+e$ is a unit of $B$ and its inverse $u$ satisfies $1-su\in J$. Next approximate $f_i u$ modulo $J$ by $a_i=c_i+e_i$ with $\|e_i\|<1$. This gives $f_i-sa_i\in J$. If $|c_i|>1$, the element
$$
 1-c_i^{-1}(f_i/s-e_i)
$$
is a unit in $C$ by power-boundedness of $f_i/s$. This would make $f_i-sa_i$ a unit there. Hence $a_i\in B^\circ$.

Work inside $D[1/s]$ with the algebraic rings of definition
$$
 W=B^\circ[f_i/s],\qquad V=D^\circ[f_i/s],\qquad E=D^\circ+TV .
$$
Let $w\in K$ satisfy $0<|w|<1$. We claim there is a single integer $N\geq0$ such that
$$
 w^N (V\cap B[1/s])\subset W. \tag{1}
$$
Indeed $1-su\in J$ implies that $s$ has an inverse modulo $TB$, by a finite geometric sum. Every element of $B[1/s]$ therefore belongs to $B+TB[1/s]$ and so belongs to $E$ after multiplying by a suitable power of $w$.

For $x=f_i/s$, write $(x-a_i)^m=Tz$ for some $m>0$ and $z\in B[1/s]$. One power of $w$ takes $z$ into $V$. This same power takes $(x-a_i)^k$ into $TV$ for all $k\geq m$. Increase it to take the finitely many lower powers into $E$. Expanding $x^k$ now gives the same bound for all powers of $x$. Multiplying the finitely many bounds for the generators gives $w^N V\subset E$. Since $TD^\circ\subset B^\circ$, we have $TV\subset W$. Finally $D^\circ\cap B[1/s]=B^\circ$. To see this, write such an element as $b/s^k=d\in D^\circ$. Choose $v\in B$ with $1-s^k v\in TB$. Then $d=bv+(1-s^kv)d\in B$ and its norm is at most one. Subtracting the $TV$ term proves (1).

The rational localisation of $D$ is uniform, and uniformity is equivalent before and after separated completion. Thus one common power of $w$ takes all power-bounded elements of the algebraic rational localisation of $D$ into $V$. The map from $B[1/s]$ preserves power-boundedness. Estimate (1) gives uniformity there and then in $C$. This argument avoids any need for injectivity after completion.

Stable uniformity yields sheafiness. Write $Y=\operatorname{Spa}(B,B^\circ)$ and $X=\operatorname{Spa}(A,A^\circ)$. On any open of $Y$ the sheaf equaliser for a rational cover induces the section topology from the product of the rational section rings. Power-bounded elements restrict to power-bounded elements. Each coordinate is therefore bounded, and the induced topology gives boundedness on the original open.

## The completed fibres

Fix $x\in X$, abbreviate its completed pair by $(H,H^+)$, and form the completed pushout of Huber pairs of $B$ and $H$ over $A$. Write $(F,F^+)$ for this pair with structural maps $a$ and $j$, respectively. The field $H$ is perfect. Indeed the fraction field of the quotient of $A$ by the support of $x$ is perfect, and taking roots preserves Cauchy families by the valuation identity for $p$-th powers.

We produce ring homomorphisms whose $p$-th powers are the maps $a$ and $j$. The map $j$ has this property by composing with inverse Frobenius on $H$. Write $t$ for the image of $T$ in $H$.

* If $t\ne0$, then $a(T)$ is a unit and the same formula $d\mapsto a(Td)/a(T)$ extends $a$ continuously to $D$. Inverse Frobenius on $D$ now gives the required homomorphism on $B$.
* If $t=0$, every positive monomial of $A$ vanishes in $H$ since some $p$-power is a positive power of $T$. For $q>1$ with $q\in G$, choose $r\in 2G$ with $0<r<q-1$. Then $U^q=U^r U^{q-r}$ with the first factor a positive monomial of $A$ and the second in $B$. Thus $a$ kills every positive monomial of $B$, and by continuity factors through the constant term in $H$. Again inverse Frobenius on $H$ suffices. This calculation excludes surviving nilpotents coming from the extra monomials at $t=0$.

The root maps are continuous and preserve the plus rings by integral closedness. They agree on $A$ because every element of $A$ is a $p$-th power. The universal property of the completed pushout gives an endomorphism $k$ of the pair $(F,F^+)$. Its composite with Frobenius is the identity since this holds on both structural maps. Ring homomorphisms commute with Frobenius, so $k$ is a two-sided inverse. This proves perfectoidness and sheafiness of the completed pair. The affinoid pullback theorem then identifies its space with $Y_x$ in the category of adic spaces.

If $Y$ admitted a perfectoid atlas, each chart would have characteristic $p$ via its structural map from $B$. Its section rings on every open would be perfect, using rational perfectoid localisations and sheaf gluing. For any global section, the local $p$-th roots agree on all overlaps by uniqueness, so they glue. Injectivity is local as well. Thus $B=\Gamma(Y,\mathcal O_Y)$ would be perfect, contradicting the missing monomial.

## Removing the origin and testing splittings

For Problem 4 the principal Zariski open $T\ne0$ is dense in the adic topology. Its complement is just the origin. Indeed a valuation killing $T$ kills every positive monomial. Continuity reduces its values on $B$ to values on the completed scalar field. The integral subring contains the valuation ring of that field, and continuity excludes the trivial coarsening. To see density, take any rational neighbourhood of the origin. Its denominator has nonzero constant term. Replacing $U$ by a sufficiently small nonzero scalar multiple of $U$ makes the Gauss norms of the positive-degree tails of the finitely many defining functions strictly smaller than the norm of that constant term. This gives a point in the same rational open where $T$ is nonzero.

Each point of the principal open belongs to a rational neighbourhood on which $T$ is invertible. The comparison with $D$ above makes every such neighbourhood perfectoid. Thus [FibreStableOpen.lean](../LocalPerfectoid/Questions/Q04/FibreStableOpen.lean) gives a proper dense perfectoid open in a sheafy affinoid with nonperfectoid global ring.

For Problem 6 suppose $f:B\to E$ were a map into a perfectoid Tate ring with a retraction $s$ satisfying $s(f(b)y)=b\,s(y)$. The retraction implies that $E$ is nonzero, hence the prime is $p$ and $E$ is perfect. Let $y^p=f(U^p)$. The identity $(TU)^p=T^pU^p$ forces $f(T)y=f(TU)$. Applying $s$ gives $T s(y)=TU$, which contradicts the missing coefficient of exponent one in $B$. This proves [the obstruction to a splitting](../LocalPerfectoid/Shared/FibreStableResults.lean) without using additivity or continuity of $s$.

## The identity tower and local density

Use [Blakestad et al., Definition 2.1](https://arxiv.org/pdf/1804.04455#page=4). For the identity tower on $Y$ the compatible maps $Z\to Y_n$ all equal a single $f$. The space of compatible sequences in the product is homeomorphic to $|Y|$ by projection to level zero. A tilde-limit must therefore give a homeomorphism $|f|$. On a covering by open affinoids $V=\operatorname{Spa}(R,R^+)\subset Z$, the ring map from the direct limit of the section rings of all affinoid opens at all levels through which $V$ factors must have dense image in $R$.

The image of a colimit of commutative rings in $R$ is the subring generated by the individual images. [AdicTowerRingImage.lean](../LocalPerfectoid/Questions/Q40/AdicTowerRingImage.lean) constructs the diagram indexed by increasing level and reverse inclusion of factoring affinoids. The theorem `approximation_eq_colimit_image` identifies the approximation subring in the limit definition with the image of the canonical map from this categorical colimit. Indeed every structural map factors through this subring, so the colimit map does as well. Conversely every generator is in its image. In our tower, any finite ring expression in pulled back sections comes from a section on a single open of $Y$ containing $f(V)$, by restricting all sections to the intersection of their opens.

Each fibre tower has the fibre itself as a perfectoid tilde-limit. For the global tower suppose $Z$ were perfectoid, and take a density chart $V$ above the origin $o$ of $Y$ given by evaluation at $U=0$. Its ring $R$ is perfect by applying the preceding gluing argument on the intersections of $V$ with a perfectoid atlas of $Z$. This allows the density chart to be chosen independently of the atlas. The set $f(V)$ is open, so choose a rational neighbourhood $L$ of $o$ contained in $f(V)$.

Choose $\lambda\in K$ with $0<|\lambda|<1$. Scaling $U^q\mapsto\lambda^{nq}U^q$ defines contractions $\sigma_n$ on $B$, using the compatible roots in $K$. They converge pointwise in norm to the constant term by polynomial approximation. Eventually the entire induced image of $Y$ lies in $L$. Indeed the denominator tends to a nonzero constant and each numerator tends to a constant of at most its norm. After division by that denominator constant the numerator images lie in $B^\circ$, and the denominator image is a unit of $B^\circ$ with inverse in $B^\circ$. These bounds hold at every adic point.

Fix such an $n$, put $d=\lambda^n$, and let $v$ be the image of the Gauss point under this contraction. Sections over $L$ pull back by the contraction to elements of $B$. For every $b\in B$,
$$
 \|\sigma_n(T)b-\sigma_n(TU)\|
   = |d|^3\,\|d^{-1}b-U\|\ \geq\ |d|^3\delta
$$
for a fixed $\delta>0$ since $B$ is closed and $U\notin B$. Choose $c\in K^\times$ with $|c|\leq |d|^3\delta$. It follows that $|Ts-TU|_v\geq |c|_v$ for every section $s$ from any open containing $f(V)$, by restriction to $L$ and pullback. At a point $v'\in V$ above $v$, compatibility of the stalk valuations transfers the inequality to $R$.

Write $j$ for the map $B\to R$. All direct-limit approximants avoid the open subset
$$
 \{r\in R: |j(T)r-j(TU)|_{v'}<|j(c)|_{v'}\}.
$$
This subset is nonempty because $R$ is perfect and solves $j(T)y=j(TU)$. Openness follows from continuity of the valuation. This contradicts the required density.

## Lean entry points

* [AdicFibreResults.lean](../LocalPerfectoid/Shared/AdicFibreResults.lean) contains `LocalPerfectoid.Fibres.problem34` for every odd prime and `problem34_three` with no parameters. Its predicate `FibreCounterexample` includes completed pushouts, adic pullbacks, uniformity of all section rings and failure of `PerfectoidAtlas`.
* [AdicTowerResults.lean](../LocalPerfectoid/Questions/Q40/AdicTowerResults.lean) contains `LocalPerfectoid.ScottishBook.Tower.problem40` and `problem40_three`. The predicate `IdentityTowerCounterexample` quantifies over every completed fibre and rules out any global perfectoid tilde-limit for the identity tower.
* [AdicTowerTilde.lean](../LocalPerfectoid/Questions/Q40/AdicTowerTilde.lean) spells out the compatible projections, product topology and dense approximation rings. [AdicTowerObstruction.lean](../LocalPerfectoid/Questions/Q40/AdicTowerObstruction.lean) produces a chart from a putative limit, and [AdicTowerLimit.lean](../LocalPerfectoid/Questions/Q40/AdicTowerLimit.lean) proves the contradiction on such a chart.

## Where finiteness matters

See [FiniteAdicFibres.lean](../LocalPerfectoid/Questions/Q34/FiniteAdicFibres.lean). The theorem `problem34_nonfinite_three` includes the failure of module finiteness. There is a positive result with that extra assumption. For a finite continuous map from a perfectoid Tate ring to a complete Hausdorff uniform Tate ring in characteristic $p$, `problem34_finite` identifies perfectoidness of the target with perfectoidness of its completed Huber-pair fibres. For a sheafy target `problem34_finite_space` gives the corresponding criterion for a perfectoid atlas. The argument uses injectivity of the algebraic fibre into the completed fibre over each maximal support. It proves that reducedness of those completed fibres already suffices.

For Problem 21 the field test by itself fails on $B$. One additional condition admits a precise formulation. Suppose the ring is complete, Hausdorff and uniform of characteristic $p$, and all its completed residue fields are perfectoid. Fix any pseudouniformizer $w$. For each power-bounded $a$ require a single power-bounded $b$ whose value differs from the unique $p$-th root of $a$ in each completed residue field by at most $|w|$ there. This one simultaneous approximation for each $a$ is necessary and sufficient, by [ResidueCriterion.lean](../LocalPerfectoid/Questions/Q21/ResidueCriterion.lean). Taking $p$-th powers turns the bound into divisibility of $a-b^p$ by $w^p$ in the power-bounded subring. One can iterate at that same precision. The criterion works for the space as well when the pair is sheafy.
