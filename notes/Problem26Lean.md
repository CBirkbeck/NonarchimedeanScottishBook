# Problem 26. An acyclic nonaffinoid perfectoid space

**Answer.** Yes. There exists a quasicompact perfectoid space $X$ which is not affinoid although every quasi-coherent $\mathcal O_X$-module is flasque. In particular every coherent module has vanishing higher cohomology. We use the ordinary analytic structure sheaf on the open subsets of an adic space.

The construction removes some higher-rank valuations from the spectrum of a perfectoid field. Its analytic functions are constant on every nonempty open. The choice of ring of integral elements is what makes the resulting space nonaffinoid.

## 1. Two rational opens

Let $k=\mathbf F_2$, $R=k[x,y]$, and let $K$ be the completion of an algebraic closure of $k(x,y)((t))$ for the extension of the $t$-adic absolute value. This is a complete algebraically closed field of characteristic two, hence perfectoid. The nonzero constants in $k(x,y)$ have norm one. In particular the residue field $\kappa$ of $K$ contains a copy of $R$. Write $\rho:K^\circ\to\kappa$ for reduction.

For a subring $D\subseteq\kappa$ write $D^*=\rho^{-1}(D)\subset K^\circ$. If $D$ is integrally closed in $\kappa$, then $D^*$ is integrally closed in $K$. Indeed, integral elements first belong to the valuation ring, then reduce to elements integral over $D$. The subring $D^*$ is open since it contains the open unit ball.

Let $D$ be the integral closure of $R$ in $\kappa$. Set $K^+=D^*$, choose lifts $u,v\in K^+$ of $x,y$ and put
$$
 Y=\operatorname{Spa}(K,K^+),\qquad
 U=\{z\in Y:1\le |u(z)|\},\qquad
 V=\{z\in Y:1\le |v(z)|\},\qquad X=U\cup V.
$$
These are rational opens $U,V$ in the affinoid perfectoid space $Y$, so $X$ is a quasicompact perfectoid space. It is spectral as a quasicompact open of a spectral space.

**A point outside $X$.** By lying over there is a prime of $D$ over $(x,y)$. Its inverse image in $K^+$ contains $u,v$ and every element of norm strictly less than one. A valuation ring of $\kappa$ dominating the corresponding local ring of $D$ gives, by composition with $\rho$, a valuation ring in $K$. The resulting valuation is continuous. For any $a\in K^\times$ its strict ball of radius $|a|$ contains $\{b:\|b\|<\|a\|\}$, since $b/a$ then has residue zero. Thus we have a point of $Y$ at which both $u$ and $v$ have value strictly below one.

## 2. Why no affinoid presentation is possible

Let $D_x,D_y$ be the integral closures of $R[1/x]$ and $R[1/y]$ in $\kappa$. We claim
$$
 D_x\cap D_y=D,\qquad D_x^*\cap D_y^*=K^+.
$$
For the first equality, an element $a$ of the intersection is algebraic over $k(x,y)$. Its monic minimal polynomial has coefficients in both localisations, since these are integrally closed domains. The intersection of the two localisations inside the fraction field is $R$ by unique factorisation. Thus $a$ is integral over $R$. The second equality follows by inverse image.

[TwentySixIntegral](../LocalPerfectoid/Questions/Q26/TwentySixIntegral.lean) checks the same calculation without choosing embeddings of fraction fields. Choose $s=x^i$, $t'=y^j$ with $sa,t'a$ integral over $R$. Scaling their minimal polynomials to that of $st'a$ shows, in each degree $l$ of a polynomial of degree $d$, that $s^{d-l}$ divides the coefficient in degree $l$ of the minimal polynomial of $sa$. Here we cancel the relatively prime factor $(t')^{d-l}$. Dividing these coefficients produces a monic relation for $a$.

**The obstruction.** Suppose $X$ had an affinoid presentation. After completion write it as $\operatorname{Spa}(B,B^+)$. The two maps
$$
 \operatorname{Spa}(K,D_x^*)\longrightarrow Y,\qquad
 \operatorname{Spa}(K,D_y^*)\longrightarrow Y
$$
induced by the identity on $K$ factor through $X$, since $u^{-1}\in D_x^*$ and $v^{-1}\in D_y^*$. Restrict both factorizations to $\operatorname{Spa}(K,K^\circ)$. They agree there, as their composites into $Y$ agree and the inclusion $j:X\to Y$ is a monomorphism.

By full faithfulness for complete sheafy affinoid pairs, the two continuous maps $B\to K$ are equal. Their common value carries $B^+$ into $D_x^*\cap D_y^*=K^+$. It defines a map $Y\to X$ whose composite with $j$ is the identity on $Y$. This is impossible since the point constructed in §1 is missing. [TwentySixObstruction](../LocalPerfectoid/Questions/Q26/TwentySixObstruction.lean) checks the argument for arbitrary affinoid presentations.

## 3. The analytic sheaf and its modules

Let $\eta$ be the rank-one point defined by the original norm of $K$. In every nonempty rational subset with denominator $g$ the denominator is nonzero and the numerators $f$ satisfy $\|f/g\|\le1$. Otherwise $g/f$ is topologically nilpotent, so every continuous valuation gives it value strictly less than one, contradicting the defining inequality.

Thus $\eta$ belongs to every nonempty open of $Y$, and in particular of $X$. The rational localisation on a nonempty rational open has underlying ring $K[1/g]=K$. Adjoining the ratios $f/g$ to the ring of definition $K^\circ$ leaves it unchanged. The topology is the original topology and the ring is complete. The sheaf axiom on the rational basis now gives
$$
 \mathcal O_X(W)=K\qquad\text{on every nonempty open }W\subseteq X,
$$
with identity restrictions under these identifications.

Let $\mathcal M$ be a quasi-coherent module, so it locally has a presentation by direct sums of copies of $\mathcal O_X$. On each presenting open these free modules are constant sheaves of vector spaces. For infinite direct sums, one uses that the constant sheaf functor preserves colimits. Every nonempty subopen is irreducible, hence connected. Maps of those free sheaves are therefore given on all nonempty subopens by a single linear map. Its cokernel sheaf is again constant there.

For the inclusion $i:\{\eta\}\to X$ the canonical map
$$
 \mathcal M\longrightarrow i_*\mathcal M_\eta
$$
is consequently an isomorphism on a cover, hence globally. In particular the restrictions between nonempty opens are isomorphisms and $\mathcal M$ is flasque. Its higher cohomology vanishes on every open, including $X$.

## 4. Which cohomology is checked?

[TwentySixMain](../LocalPerfectoid/Questions/Q26/TwentySixMain.lean) uses the sheaf of analytic rings of an actual adic space, Mathlib's sheaves of modules and sheaf cohomology in all degrees $n+1$. The theorem covers all locally finitely presented modules, which include coherent modules, and proves the stronger quasi-coherent version. The [perfectoid condition](../LocalPerfectoid/Questions/Q26/TwentySixPerfectoid.lean) is an open cover by spectra of complete perfectoid Tate pairs. Nonaffinoidness is tested against arbitrary Huber pairs.

The result is about $\mathcal O_X$. It makes no assertion of acyclicity for $\mathcal O_X^+$ or about a different Grothendieck topology. The distinction is relevant here because the ring of integral elements varies even on opens whose analytic ring is the same field.
