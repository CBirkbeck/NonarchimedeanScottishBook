# Problem 25. A finite-level criterion and the Jacobian of a polydisc map

**Further result.** The [boundary test](Problem25Boundary.md) gives a direct argument from local density on a tilde-limit to a criterion using only the function fields of a distinguished reduction. The [formal-model and curve results](Problem25Models.md) also apply to some nonaffinoid spaces. The new Lean proofs include the single Gauss field test and the algebraic bound for singular and reducible special fibres.

**Scope of the formalisation.** The [affinoid theorem](../LocalPerfectoid/TwentyFiveAffinoid.lean) proves the Jacobian criterion for the existence of an affinoid perfectoid limit of the closed unit polydisc with dense images of the finite-level global sections. The [ring theorem](../LocalPerfectoid/TwentyFiveMain.lean) concerns the canonical completed direct limit. Both are unconditional for finite flat endomorphisms over a perfectoid field. The general local criterion and the passage from an arbitrary perfectoid tilde-limit to the polynomial test in §§1–3 below are arguments for review. Section 5 explains the precise Lean coverage.

Let $K$ be a perfectoid field with residue field $k$ of characteristic $p$. Let $X$ be a rigid space over $K$, viewed as an adic space locally of finite type over $\operatorname{Spa}(K,K^\circ)$, and let $f:X\to X$ be finite flat over $K$. We use the tilde-limit of Scholze–Weinstein, Definition 2.4.1, with density of functions on an affinoid cover.

**Polydisc criterion.** On the closed unit $d$-dimensional polydisc let $F$ be the map obtained from $f$ by reducing its coordinate functions modulo $K^{\circ\circ}$. The tower admits a perfectoid tilde-limit if and only if

$$
                  J(F^{\circ d})=0
$$

as a **matrix of polynomials** over $k$. For $d=1$ this says precisely $F'=0$. For example, $T\mapsto T^p+cT$ works when $|c|<1$ and fails when $|c|=1$. In dimension two, $(S,T)\mapsto(T,S^p)$ works, whereas $(S,T)\mapsto(S,T^p)$ fails. Both Jacobian determinants vanish after reduction. In general the cyclic shift with last coordinate $T_1^p$ shows the bound $d$ is sharp.

## 1. A criterion without a smoothness assumption

Fix $h\in K$ with $0<|h|<1$ and $|p|\le |h|^p$. Put $q=|h|^p$. For an affinoid open $U\subseteq X$, write $U_n=(f^n)^{-1}U$ and $A_n=\mathcal O(U_n)$. They are affinoids because $f$ is finite. Denote by $\|\cdot\|_n$ the spectral seminorm, so nilpotents have norm zero. Call $U$ good if the following condition holds.

For every $n\ge 0$ and $a\in A_n$ with $\|a\|_n\le1$, there exist $m\ge n$ and $b\in A_m$ such that

$$
       \|(f^{m-n})^*a-b^p\|_m\le q. \tag{1}
$$

In particular $\|b\|_m\le1$. Only functions and inequalities on finite levels occur here. The depth $m$ is allowed to depend on the function.

**General criterion.** The tower has a perfectoid tilde-limit if and only if for every compatible sequence of adic points $f(x_{i+1})=x_i$ there are $j$ and a good affinoid neighbourhood of $x_j$. If $X$ is quasicompact this is equivalent to the existence of a **finite affinoid cover of $X$ by good opens**.

For the last assertion, goodness passes to $f^{-1}U$ by dropping the first level. A quasicompact $X$ is covered by finitely many affinoids. Over each such affinoid at level zero, the inverse system consists of spectral spaces and spectral maps, so its limit is quasicompact. Finitely many good cylinders suffice and can be pulled back to one level. Their union contains every point of the eventual image of the iterates. Indeed, the images $f^n(X)$ are clopen, by finite flatness, and stabilize since there are only finitely many connected components. On the stable image $f$ is surjective. Its clopen complement has eventually empty inverse images and is covered by finitely many vacuously good affinoids. This also explains the path formulation for nonquasicompact spaces.

## 2. Proof of the general criterion

**The spectral completion.** On a tower $(U_n)$ set $D=\varinjlim A_n$ and give $[a]$ its eventual spectral seminorm. For fixed $n$, the images of $U_m\to U_n$ for $m\ge n$ form a decreasing chain of clopen subspaces, hence stabilize at a union $S_n$ of connected components. The image is clopen because a finite locally free algebra has locally constant rank, with nonempty fibre exactly in positive rank. The $S_n$ map surjectively onto one another, as one sees by taking a common sufficiently large $m$. They therefore consist precisely of the projections of compatible paths. It follows that

$$
    \|[a]\|=\sup_{S_n}|a|=\|(f^{m-n})^*a\|_m
       \quad(m\text{ sufficiently large}).
$$

The suprema use rank-one points. Surjectivity also holds on rank-one points by extension of valuations under finite maps.

Let $B$ be the separated completion. The seminorm is power-multiplicative, so $B$ is uniform and $B^\circ$ is its closed unit ball. Each member of that ball can be approximated arbitrarily well by elements of some $A_n$ of norm at most one, by the eventual equality above. Hence (1) is equivalent to Frobenius being onto $B^\circ/h^p$. In one direction approximate an element of $B^\circ$ to precision $q$ and use (1). In the other, approximate a root modulo $h^p$ by a finite-level function to precision $q$, then pass to a stage where the norm of the error has stabilized. The estimate $|s^p-t^p|\le |s-t|$ on the unit ball suffices.

This Frobenius test is equivalent to perfectoidness. Explicitly, after solving $a=b_0^p+h^p a_1$ with integral terms, repeat on $a_1$ and so on. In mixed characteristic a finite sum $\sum_{i<N}h^i b_i$ gives the requisite root modulo $p$ once $|h|^{pN}\le|p|$. In equal characteristic the series converges to an exact root. Conversely a root modulo $p$ works modulo $h^p$. In particular the choice of $h$ did not affect the criterion.

**From good opens to a space.** For a good $U$, the space $\operatorname{Spa}(B,B^\circ)$ is an affinoid perfectoid tilde-limit of the $U_n$. To check the underlying topology, replace each $U_n$ by its reduced stable part $(S_n)_{\mathrm{red}}$. This leaves the inverse limit of topological spaces unchanged. Restriction from $A_n$ to this part is onto, since $S_n$ is clopen. On the resulting reduced affinoid algebras the spectral norms induce the given topologies, the transition maps are isometries, and the full rings of power-bounded elements give compatible rings of definition with ideal $(h)$. Here we use the usual rigid affinoid pairs with full plus rings. The direct limit has this same unit ball topology and its completion is $(B,B^\circ)$, by the preceding paragraph. Apply Scholze–Weinstein, Proposition 2.4.2, and invariance of the adic spectrum under completion. Density for the original tower holds by construction.

The good cylinders cover the topological limit under the path condition. Each intersection comes from an open at a common finite level. The two perfectoid models restricted there are tilde-limits of the same open tower by Scholze–Weinstein, Proposition 2.4.3. By Proposition 2.4.5 they are uniquely isomorphic over the tower. These identifications satisfy the cocycle condition, so gluing gives a perfectoid tilde-limit.

**From a perfectoid tilde-limit to good opens.** We give the local argument to clarify which affinoids are used. One cannot simply assume that the entire inverse image of any affinoid open is affinoid perfectoid with dense global functions.

Fix a path and its point $x$ in a perfectoid tilde-limit $Y$. Restrict first to the inverse image of an affinoid neighbourhood at level zero by Proposition 2.4.3. The corresponding levels $Y_i$ are now affinoid rigid spaces. All intersections of two affinoid opens in a level are affinoid, by separatedness. Choose an affinoid $W=\operatorname{Spa}(A,A^+)$ of the density cover containing $x$. The finite-level affinoids containing the respective projections of $W$ give a filtered collection under pullback and intersection. In particular any finite list of functions in $A$ admits simultaneous approximations on a single such affinoid.

Choose an affinoid perfectoid neighbourhood $P\subseteq W$ of $x$, and a cylinder $x\in\pi_i^{-1}V\subseteq P$ with $V\subseteq Y_i$ affinoid. Inside $W$ take a rational neighbourhood $Q$ of $x$ contained in this cylinder. The same rational inequalities on $P$ cut out $Q$, so $Q$ is affinoid perfectoid. Write its data as $|a_l|\le |g|\ne0$ and include $h^N$ among the numerators for $N$ large. This is possible because $g$ is a unit on $Q$ and $Q$ is quasicompact. Approximate all $a_l,g$ on $W$ by functions on one finite-level affinoid $D_j\subseteq Y_j$ containing $\pi_j(W)$, with $j\ge i$. Take errors in $h^{N+1}A^+$ and keep $h^N$ fixed. The ultrametric inequality, including at higher ranks, shows that the locus in $W$ is unchanged. The new inequalities define a rational subdomain $U$ of $D_j\cap (Y_j\to Y_i)^{-1}V$. Its full inverse image is $Q$ because the inverse image of $V$ was contained in $W$.

The rings of the full finite-level preimages of $U$ have dense image in $\mathcal O(Q)$. Indeed, if $D_s$ is any affinoid furnishing an approximant on $W$, the preimage of $U$ at a sufficiently high level is contained in the preimage of $D_s$. At a common level the stable image of that preimage of $U$ lies in the preimage of $D_s$, and this stable image is reached at finite depth. Thus the closure contains the restrictions of $A$. It contains the rational fractions defining $Q$ as well, using the approximated data on $U$. These generate a dense subalgebra by rational localization.

Finally, the spectral norm on the perfectoid algebra $\mathcal O(Q)$ evaluates a finite-level function by the supremum on precisely the stable image. A compatible sequence of rank-one points gives a rank-one point of $Q$ here. Indeed, take the maximal generalization of its point in $Q$. It is rank one and has the same projections since rank-one points at the levels have no proper generalizations. The spectral completion for $U$ is therefore $\mathcal O(Q)$, proving (1) for $U$. This proves necessity.

## 3. The closed polydisc

Write $A=K\langle T_1,\ldots,T_d\rangle$. Its Gauss norm equals its spectral norm. A nonempty finite flat self-map is surjective by connectedness, so pullback preserves this norm. Consequently reduction gives an injection

$$
    \sigma:k[T_1,\ldots,T_d]\hookrightarrow k[T_1,\ldots,T_d],
       \qquad T_i\longmapsto F_i.
$$

The Gauss point is fixed and its completed residue field has residue field $k(T_1,\ldots,T_d)$. For the latter fact, a nonzero Tate series can be normalized to have norm one by dividing by a largest coefficient. Reducing quotients then gives precisely the rational function field, which is unchanged on completion.

Assume a perfectoid tilde-limit exists. Apply the criterion to the constant Gauss path, obtaining a good neighbourhood. Apply (1) to the restriction of any integral polynomial lifting $G\in k[T_1,\ldots,T_d]$. Evaluating at the Gauss point at the later level and reducing gives $\sigma^m G=H^p$ in the rational function field for some $m$. Since $H$ is integral over the polynomial ring, it belongs to the polynomial ring. Thus Frobenius is surjective on the stationary polynomial colimit.

Conversely, suppose that for some $r$ each $\sigma^r T_i$ is a $p$-th power in the polynomial ring. Lift those roots to integral polynomials $H_i$. Then

$$
            \max_i\|(f^r)^*T_i-H_i^p\|<1.
$$

Choose $h$ as in §1 with $|h|^p$ at least this maximum, using the nondiscrete valuation. Modulo $h^p$, every integral Tate series becomes a polynomial and every scalar coefficient has a $p$-th root, since $K$ is perfectoid. Frobenius is additive modulo $h^p$. Substitution therefore gives (1) on the entire polydisc with $m=n+r$ for every $n$. In dimension zero the space is already the base field point.

## 4. Why the dimension bounds the iterate

Let $R=k[T_i:i\in I]$, $d=|I|$ and $L=\operatorname{Frac}(R)$. The following algebraic steps are proved in `LocalPerfectoid/TwentyFive.lean`, in namespace `ScottishTwentyFive`.

* `surjective_power_iff` identifies surjectivity of the $p$-th power map on an actual direct limit under $\sigma$ with the property that each $G$ becomes a $p$-th power after some iterate. This uses only equality at a common finite level.
* `pderiv_zero_iff` identifies $R^p$ with the simultaneous kernel of the partial derivatives. A nonzero coefficient forces every exponent in its monomial to be divisible by $p$. Perfectness supplies the coefficient roots.
* Extend $\sigma$ to $L$. The chain rule gives a $\sigma$-semilinear operator $D$ on the $d$-dimensional vector space of gradients over $L$, with $D(\nabla G)=\nabla(\sigma G)$. Explicitly its $i$-th coordinate on $v$ is $\sum_j \sigma(v_j)\partial_i(\sigma T_j)$. By `semilinear_bound`, a vector killed by any iterate of $D$ is killed by $D^d$. The kernels form an increasing chain of subspaces, and equality at one step forces equality at all later steps.
* `polydisc_criterion` now gives the stated matrix test. Each $\nabla T_i$ is eventually killed under the colimit hypothesis and hence killed at step $d$. Conversely vanishing at step $d$ gives a $p$-th power for every pulled-back polynomial by the chain rule. The one-variable statement also has a separate proof in `disc_criterion`.

## 5. What the Lean proofs check

The namespace is `ScottishTwentyFive`. All of the following results are proved for mixed and equal characteristic.

* [`Presentation.perfectoid_iff`](../LocalPerfectoid/TwentyFiveAnalytic.lean) proves the fixed-precision test for a complete uniform Tate ring presented by a dense stationary tower reflecting power-boundedness.
* [`Isometric.presentation`](../LocalPerfectoid/TwentyFiveCompletion.lean) constructs this presentation on the completion of the algebraic direct limit. [`Isometric.spa_limit`](../LocalPerfectoid/TwentyFiveSpa.lean) proves the homeomorphism onto compatible paths in the product of the finite-level adic spectra. It identifies each projection with the pullback of a valuation along the corresponding ring map. In particular, this checks higher-rank valuations as well.
* [`Disc.jacobian_iff`](../LocalPerfectoid/TwentyFiveDisc.lean) constructs the polynomial reduction on the Gauss unit ball, proves that its induced transition is injective and proves the Jacobian test for any such presentation. The formalisation chooses one scalar controlling all the finitely many errors together with $p$.
* [`Disc.problem25_polydisc`](../LocalPerfectoid/TwentyFiveMain.lean) takes an actual finite flat $K$-algebra endomorphism of $K\langle T_i:i\in I\rangle$, with $I$ finite. Flatness implies injectivity since the source is a domain. Finiteness and injectivity give a topological embedding. The embedding preserves and reflects topological nilpotence after every scalar rescaling. Since a nonzero Gauss norm is the norm of a coefficient, this proves isometry. Thus the ring criterion has no hypotheses about an ambient limit or reduction.
* [`Disc.problem25_affinoid`](../LocalPerfectoid/TwentyFiveAffinoid.lean) proves the same Jacobian test for the existence of a perfectoid Huber pair with the necessary topology and global density. The definition `AffinoidLimit` requires a complete Hausdorff perfectoid Tate ring with a ring of integral elements, the sheaf condition for every compatible presentation, continuous compatible maps of pairs from all levels, density of the union of the images, and the homeomorphism just described. The test permits an arbitrary ring of integral elements on the limit. The finite levels have their full rings of power-bounded elements.

One step in necessity is useful beyond the polydisc case. Let $z$ project to the constant Gauss path. If the image of $a$ at any one stage is power-bounded in the limit, choose a pseudouniformizer $t$ at that stage. The images of $ta^n$ are topologically nilpotent and hence lie in the chosen plus ring for every $n$. Evaluating at $z$ gives $\|t\|\|a\|^n\le1$ for every $n$, hence $\|a\|\le1$. This proves reflection of power-boundedness without requiring a full plus ring upstairs. The same argument gives `Isometric.affinoidLimit_iff` for any isometric stationary tower with multiplicative norm and a fixed pseudouniformizer satisfying $t^p\mid p$ integrally. Its criterion quantifies only over finite-level elements and powers of the transition.

## References and scope

* [Kedlaya, The Nonarchimedean Scottish Book, Problem 25](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_25).
* [Scholze–Weinstein, Moduli of $p$-divisible groups, §2.4](https://arxiv.org/abs/1211.6357). Only the open-immersion case of Proposition 2.4.3 is used.
* [Scholze, Perfectoid spaces, §§5–6](https://people.mpim-bonn.mpg.de/scholze/PerfectoidSpaces.pdf), for the algebra criterion and stability under rational localization.
* Compare [Shen, Perfectoid Shimura varieties of abelian type, Lemma 2.2.4](https://arxiv.org/abs/1507.01824) for affinoid covers of finite towers. The proof above allows the stage to increase before choosing each affinoid and checks density on its full inverse images.

The general criterion is a family of tests on finite levels and need not be a finite algorithm. The closed polydisc criterion is a finite polynomial identity. The remaining formal gap is the passage from local density on an arbitrary affinoid cover to the finite-level approximation test, including when the putative limit is nonaffinoid. The general criterion for arbitrary rigid spaces also requires formalising the local constructions and gluing in §2.
