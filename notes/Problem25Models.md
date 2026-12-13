# Problem 25 beyond affinoids

These are proposed extensions of the [boundary test](Problem25Boundary.md). Section 1 allows nonaffine formal models. Section 2 gives an obstruction requiring no invariant model, and §3 applies it to curves. The geometric arguments are for review. The algebraic parts in Lean are linked below.

## 1. A finite self-map of a formal model

Let $K$ be perfectoid, $k$ its residue field, and $\mathfrak X$ a quasi-compact quasi-separated admissible formal $K^\circ$-scheme, locally topologically of finite type, with **reduced** special fibre $Z$ over $k$. Suppose an endomorphism $f$ of its rigid generic fibre extends to a finite locally free surjective self-map $F$ of this model. Write $F_0$ for the special-fibre map. Put $d=\dim Z$ and choose $s>0$ for which $F_0^s$ fixes all generic points. Such an $s$ exists by surjectivity and finiteness of the number of components.

**Criterion.** The tower along $f$ has a perfectoid tilde-limit exactly when
$$
           (F_0^{sd})^* k(\eta)\ \subseteq\ k(\eta)^p
             \qquad\text{for each generic point }\eta\text{ of } Z. \tag{1}
$$
Here $Z$ is assumed nonempty. Individual dimensions and return times suffice as in the affinoid case. Smoothness and irreducibility of $Z$ are unnecessary. In particular, for a smooth proper curve with integral good reduction and a finite flat self-map of the model, this is inseparability of the special-fibre map.

### Formal affines and the necessity of (1)

For a formal affine $\mathfrak U=\operatorname{Spf}C$ put $D=C[1/\pi]$ for a scalar pseudouniformizer $\pi$. We have
$$
       C=D^\circ,\qquad C\otimes_{K^\circ}k=\widetilde D.
$$
Indeed present $C$ as a quotient of a restricted power series ring over $K^\circ$. Torsion-freeness gives the injection into $D$. The quotient Gauss norm over $K$ is attained by representatives, so its unit ball is precisely $C$, all its positive values lie in $|K^\times|$, and its open unit ball is $\mathfrak m_K C$. Since $C/\mathfrak m_K C$ is reduced, a norm-one element has norm-one powers. Rescaling proves power-multiplicativity and identifies the norm with the spectral norm. The same argument works on every smaller formal affine.

For each generic point $\eta$ the Shilov point above it is thus well defined on any formal affine containing $\eta$. The points agree on overlaps, by functoriality of the specialization map and uniqueness above $\eta$. Equivalently, restriction to a principal formal open containing $\eta$ preserves the point because the inverted function has value one there. The same reasoning shows that $f$ permutes these points as $F_0$ permutes the generic points. Their ordinary residue fields are $k(\eta)$ by the separator argument in [§2 of the boundary test](Problem25Boundary.md). Applying the local density argument to the periodic paths and the field-degree bound proves necessity of (1).

### Uniformity on moving opens

The main issue in sufficiency is that the domains $(F^n)^{-1}\mathfrak U$ can be different at every level. We verify that one iterate and one scalar work on all of them.

On $Z$ consider the finite normalization algebra $\nu_*\mathcal O_{Z^\nu}$ in its total quotient sheaf. Its subsheaves of elements whose $p^m$-th powers are regular are coherent submodules. On an affine this is the ascending chain in [§4 of the boundary test](Problem25Boundary.md). It commutes with localization, since a denominator can be cleared and then raised to a $p^m$-th power. A finite affine cover gives a common stabilization index $e$.

Put $N=sd(e+1)$. For every open $V\subset Z$ and section $a\in\mathcal O_Z(V)$, the section $(F_0^N)^*a$ has a regular $p$-th root on $(F_0^N)^{-1}V$. In fact the same generic points occur in both opens because $F_0^s$ fixes them. Iterating (1) gives a tuple of rational $p^{e+1}$-th roots there. These roots are integral, so they are sections of the normalization. By stabilization their $p^e$-th powers are regular. This proves the assertion simultaneously across intersections of components. The roots are unique since the scheme is reduced.

Choose a finite formal affine cover of $\mathfrak X$. On each member choose finitely many topological generators, then lift the special-fibre roots of their $F^N$-pullbacks on the full preimage, which is affine by finiteness. All the errors have norm strictly less than one. Choose $h\in K$ with $0<|h|<1$ so close to one that these errors belong to $h^p$ times the corresponding unit balls and $|p|\le |h|^{p^2}$. This is a single finite choice. Pullback modulo $h^p$ now takes every local section into a $p$-th power **locally**. On the chosen covers this holds by algebraic generation modulo $h^p$ and perfection of the constants modulo $h^p$ in the sense of surjective Frobenius. It passes to principal opens by localization, since a root of a unit is a unit. The reductions of these formal affines modulo $h^p$ are ordinary affine schemes.

Two local roots agree modulo $h$. On every smaller formal affine their difference $b$ satisfies $b^p=0\bmod h^p$, so $\|b\|\le |h|$ by power-multiplicativity. Thus the roots glue modulo $h$ on the entire preimage. If the original open is any formal affine, so is the preimage, and a section modulo $h$ there lifts to a section of its ring. We obtain a root modulo $h$ with the same $N$ for **every** such affine. Taking the original open to be $(F^n)^{-1}\mathfrak U$ proves the fixed-precision condition at all levels. If a precision of the form $w^p$ is desired, choose $0<|w|<1$ with $|w|^p\ge |h|$.

On each initial affine the spectral completion of the tower of preimages is therefore perfectoid and supplies an affinoid tilde-limit. Surjectivity of the finite maps gives isometries for the spectral norms. On overlaps restrict the limits to the inverse images of the overlapping opens. These are tilde-limits by [Scholze–Weinstein, Proposition 2.4.3](https://arxiv.org/pdf/1211.6357#page=20). Proposition 2.4.5 gives the unique identifications over the tower by testing on perfectoid affinoids, so the cocycle condition holds. Gluing gives the desired space, with the homeomorphism and density verified on the initial cover.

The field-degree and simultaneous normalization arguments are in [TwentyFiveComponents.lean](../LocalPerfectoid/TwentyFiveComponents.lean). Their application to the model and the gluing of roots modulo $h$ are mathematical arguments.

## 2. A singular-curve obstruction

**Claim.** Let $X$ be a connected reduced quasi-compact quasi-separated rigid analytic curve of pure dimension one over $K$, singular at some point. Then every finite flat self-map has degree one, and its tower has no perfectoid tilde-limit.

The degree assertion is algebraic. Use the finite normalization $\nu:X^\nu\to X$ and its defect sheaf
$$
       \mathcal D=\nu_*\mathcal O_{X^\nu}/\mathcal O_X .
$$
This is a coherent sheaf of finite support. On each reduced affinoid curve its sections are a finite module killed by a non-zero-divisor, by clearing denominators for finitely many integral generators in the total fraction ring. Such a quotient is finite-dimensional over $K$. Quasi-compactness makes the support finite globally. As $K$ is perfect, normality for this curve is equivalent to regularity and smoothness. Thus $\delta=\dim_K H^0(X,\mathcal D)$ is positive and finite.

Write $q$ for the constant positive rank of $f$. There is an injection
$$
             f^*\nu_*\mathcal O_{X^\nu}\longrightarrow \nu_*\mathcal O_{X^\nu}
$$
on the source. Indeed on an affinoid with ring $A$ and full preimage of ring $B$, flatness embeds $\bar A\otimes_A B$ in $S^{-1}B$, where $S$ is the set of non-zero-divisors of $A$. They remain non-zero-divisors on $B$ by flatness. In the total fraction ring of $B$ the image is integral over $B$, hence lies in $\bar B$. These maps are canonical and identify the respective copies of $B$. Passing to the quotients gives $f^*\mathcal D\hookrightarrow\mathcal D$.

But $\dim_K H^0(X,f^*\mathcal D)=q\delta$. By finite pushforward and the projection formula this is the dimension of the sections of $\mathcal D\otimes f_*\mathcal O_X$. On the finite Artinian support each locally free module of rank $q$ is free of that rank. Thus $q\delta\le\delta$, forcing $q=1$. A unital finite locally free algebra of rank one is the base ring, as follows fibrewise from the unit and then by Nakayama. Hence $f$ is an automorphism.

A smooth open of the curve has a rank-one point whose completed residue field has imperfect ordinary residue field. For example, after a finite extension to make a smooth classical point rational, take the Gauss point of a small closed coordinate disc in an étale coordinate neighbourhood supplied by the inverse function theorem. Its residue field is $k'(t)$. On projecting to $X$ the upstairs field is finite over the downstairs one. The downstairs field cannot be perfectoid, since its finite extension would then have perfect residue field. Under an automorphism the compatible path through this point has constant completed residue field up to isometric isomorphism. Equation (2) of the [boundary argument](Problem25Boundary.md) rules out a perfectoid tilde-limit.

### The Lean conductor argument

There is a second proof for a connected reduced affinoid curve with normalization $A\subseteq B$ and pullback extending to $\tau:B\to B$. Choose a regular element $c$ with $cB\subseteq A$. If $q\ge2$, then $A/\tau(c)A$ is locally free of rank $q$ over $A/cA$ via $\tau$. The base is Artinian, so choose $v\in A$ such that $1,v$ are part of a basis. This is possible since the unit is nonzero in every fibre. Thus for $a,b,t\in A$,
$$
            v\tau(a)-\tau(b)=\tau(c)t\quad\Longrightarrow\quad a\in cA.
$$
For $x,y\in B$ with $v\tau(x)-\tau(y)\in A$, multiply by $\tau(c)$ and apply this implication to $cx,cy$. Cancellation gives $x\in A$. In particular, if $\tau(x)\in A$, take $y=0$ to see that $x\in A$. The induced map on the finite-dimensional $K$-space $B/A$ is injective and therefore surjective. For every $x\in B$ one can now choose $y$ with $v\tau(x)-\tau(y)\in A$. Hence $B=A$.

[`conductor_obstruction`](../LocalPerfectoid/TwentyFiveConductor.lean) proves this second argument for any finite-codimension subalgebra. It takes the regular conductor element and the displayed coefficient implication as hypotheses. The construction of those data for a finite flat map of affinoid curves, and the global sheaf argument, are outside Lean.

## 3. Proper curves of genus at least two

Suppose first that $X$ is the analytification of a smooth projective geometrically connected curve of genus $g\ge2$. By rigid GAGA its finite flat self-map comes from an algebraic self-map. In characteristic zero, Riemann–Hurwitz forces degree one, so the same smooth-point argument rules out perfectoidness. In characteristic $p$, factor the self-map through an iterated relative Frobenius followed by a separable morphism to $X$. The twist has genus $g$, so Riemann–Hurwitz again gives degree one for the separable factor.

Consequently in characteristic $p$ the answer for these curves is **yes exactly for degree greater than one**. For a positive Frobenius exponent the pullback admits exact $p$-th roots on the inverse images of all affinoids. To see this, untwist coefficients using perfection of $K$, and use that relative Frobenius is absolute Frobenius followed by the isomorphism of underlying ringed spaces induced by the base automorphism. On analytifications the assertion follows on coordinate rings and rational localizations, then by completeness, since taking the unique root scales the spectral norm by its $p$-th root. Integral sections have integral roots. The affinoid construction and overlap argument of §1 therefore apply directly.

Section 2 already rules out singular reduced connected proper curves independent of genus. The case of arbitrary dynamics on a smooth projective line with bad reduction is outside these criteria.
