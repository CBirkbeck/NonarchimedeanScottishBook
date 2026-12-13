# Problem 30. Direct gluing and the outer stalk

[Problem 30](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_30) asks about the stalks of complete strongly noetherian Tate–Huber pairs. In the [ordinary construction](Problem30Ordinary.md) there is a shorter route through the main induction. One can glue noetherianity modulo a fixed element **in the original Banach rings**, even when that element is a zero divisor. A related estimate identifies the constrained annuli with the rational sections near the chosen point. It gives the full associated graded ring of the proposed counterexample.

The abstract approximation lemmas, endpoint estimates and gluing theorem below have Lean proofs. The application to the constrained algebras and the calculation of the stalk are mathematical arguments for review. They depend on the construction, including its bounded difference map and local Weierstrass argument, which still needs formalization.

## 1. Direct gluing

Write $F$ for a complete nontrivially valued field. Suppose we have an exact sequence
$$
  0 \to A \xrightarrow{(l,r)} B\oplus C
  \xrightarrow{p-q} D \to 0,
$$
where $B,C,D$ are commutative Banach $F$-algebras, $B,C$ are Tate rings, $D$ is noetherian, and $p,q$ are contractive $F$-algebra maps with dense image. The maps $l,r$ are ring homomorphisms. Assume the following condition on $p$, and likewise on $q$.

> For $x\in B$ and $\|p(x)\|<\delta$, there exists a unit $u\in B$ such that $\|ux\|<\delta$ and $\|p(u^{-1})\|\le 1$.

**Gluing theorem.** For $g\in A$, if $B/(l(g))$ and $C/(r(g))$ are noetherian then $A/(g)$ is noetherian.

**Proof.** Every ideal of $B$ containing $l(g)$ is finitely generated, by lifting generators modulo $l(g)$ and adjoining $l(g)$. Its closure is also such an ideal, hence finitely generated. This implies the original ideal is closed. Indeed the generators of the closure give a continuous surjection from a finite free Banach module onto it. Approximate the generators by elements in the original ideal. Surjectivity is open in the operator norm, so sufficiently close approximations still generate the closure.

Fix a tuple $a\in B^m$ whose ideal contains $l(g)$. By closedness and open mapping there is a constant $K>0$ such that each $e\in(a)$ can be written $d\cdot a=e$ with $\|d\|\le K\|e\|$. Let $z\cdot p(a)=0$ in $D$. Approximate $z$ by $p(v)$ with $v\in B^m$ so closely that
$$
 \|z-p(v)\|<\varepsilon/2,\qquad
 \|p(v\cdot a)\|<\varepsilon/(2K).
$$
Choose $u$ as above for $x=v\cdot a$. Lift $ux$ to $d\cdot a$ with $\|d\|<\varepsilon/2$. Then
$$
   (v-u^{-1}d)\cdot a=0,\qquad
   \|z-p(v-u^{-1}d)\|<\varepsilon .
$$
This proves density of the relations coming from $B$. The proof for $C$ is identical.

For any tuple of $A$ containing $g$, the relation module on $D$ is finite since $D$ is noetherian. It is complete since it is a kernel. By the [perturbation argument](Problem30Patching.md#2-noetherianity-across-a-cut) the difference of the two relation modules surjects onto it. In particular, membership in the tuple's ideal can be checked on the two sides. Given two coefficient vectors expressing the local memberships, their discrepancy on $D$ is a relation. Subtract its lifts and glue the corrected coefficients.

Finally, let $I\subseteq A$ contain $g$. Its extensions to $B,C$ are finitely generated. Choose one finite subset of $I$ generating both extensions and include $g$. Every member of $I$ belongs to the ideal of that tuple by the preceding paragraph, proving the assertion. $\square$

See [ThirtyNext.lean](../../LocalPerfectoid/ThirtyNext.lean), especially `Endpoint.dense_liftable` and `noetherian_modulo_cut`. This avoids any need to prove that multiplication by $g$ has closed image or is injective, to put Banach norms on the quotients, or to establish flatness of maps between them.

### Application to the ordinary annulus

On a rational cut $t=h/L$ with $L>0$, write
$$
       v=\pi^h T^L,\qquad u=v^{-1}.
$$
Use the sides $B=A_{[l,t]}(n)$, $C=A_{[t,r]}(n)$ and overlap $D=A_t(n)$. The unit $v$ has norm one at $t$ and norm $c=\exp((l-t)L)<1$ at $l$. Both $v$ and $u$ have zero mixed derivatives of every positive order. Thus
$$
  \|v^N x\|_B\le\max(\|p(x)\|,c^N\|x\|_B),
  \qquad \|p(u^N)\|=1 .
$$
Taking $N$ large supplies the required unit. On the other side take $u^N$. This implication is `endpoint_of_decay`. The overlap is finite over the ordinary rational singleton, since only finitely many coordinates are free at $t<b$. The exactness and density hypotheses are precisely the unquotiented ones in the [ordinary construction](Problem30Ordinary.md#surjectivity-of-the-difference-map).

Consequently the whole of §5 of the [longer draft](Problem30.md) can be replaced by the gluing theorem. The local step in §6 only needs noetherianity modulo $g$. At an exceptional irrational radius the distinguished series argument gives this first modulo $g^2$, then modulo $g$. One applies the gluing theorem successively at the rational cuts for the same $g$. The finite retraction argument finishes the induction as before.

### One-step proof of the difference map

The iterative part of the [coefficient replacement argument](Problem30Ordinary.md#surjectivity-of-the-difference-map) also simplifies. Fix a cut. Let $P=\{i:s_i<t\}$ and take the finite list $e_J=\epsilon_J$ for $J\subseteq P$. In the overlap, a **scalar term** $H$ means a monomial of the displayed form in that argument with all free components except the empty component zero. The constrained components are supplied by the contractive derivations. In particular $\|e_JH\|=\|H\|$.

Fix $0<c<1$ equal to the uniform correction factor $\exp(-\gamma)$ there. The two replacements, **before** inserting any free factors, give
$$
   \max(\|b_H\|,\|d_H\|)\le M\|H\|,\qquad
   \|H-(p(b_H)-q(d_H))\|\le c\|H\|
$$
for $M=\exp(C)$. For nonnegative Laurent degree take the left replacement with $d_H=0$. For negative degree take the right replacement with $b_H=0$, using a minus sign in $d_H$. In both cases all nonempty free components vanish in the trace. The residual norm bound follows by expanding the product difference once, since each summand contains at least one correction.

By density choose $u_J\in B$ and $v_J\in C$ with traces within $c/M$ of $e_J$. There is a single bound $K$ on all their norms by finiteness of $P$. The pair $(u_J b_H,v_J d_H)$ then lifts $e_J H$ with error at most $c\|H\|$ and norm at most $KM\|H\|$. Indeed each error from an approximate free factor is bounded by $(c/M)M\|H\|$.

For any $y\in D$ truncate its finitely many free Laurent series and expand the retained coefficients in $\pi$ and squares as in the ordinary construction. This gives a finite sum of $e_JH$ with every $\|H\|\le\|y\|$ and error at most $c\|y\|$. The ultrametric inequality gives the same relative error bound for one lift of the sum to a pair of norm at most $KM\|y\|$. Reapply the procedure to the residual as an arbitrary element of $D$. The lifting pairs are summable and their sum lifts $y$ exactly. No induction on free subsets or control of the algebraic form of successive residuals is needed.

The formal statement is `difference_of_scalar_terms` in [ThirtyNextDifference.lean](../../LocalPerfectoid/ThirtyNextDifference.lean). The finite expansion and the one-step estimates for scalar terms are inputs.

## 2. Sections on the outer chart

Now take $n=0$, $l=a$, $r=b$, and $A=A_{[a,b]}(0)$. Write $U_t$ for the rational chart $|u|\le 1$. We claim the completed rational localization is $C=A_{[t,b]}(0)$.

First, $A$ maps densely to $C$. The difference map admits a uniform lifting constant $M\ge 1$ by open mapping, so every $d\in D$ equals $p(y)-q(z)$ with $\max(\|y\|,\|z\|)\le M\|d\|$. For given $c\in C$, choose $b'\in B$ with $p(b')$ close to $q(c)$. Lift $p(b')-q(c)$ to a small pair $(y,z)$. The pair $(b'-y,c-z)$ glues to a global element with right restriction close to $c$.

The map $A\to C$ is contractive and $\|r(u)\|=1$, hence continuous also for the rational localization topology. For the converse, take $x\in A$ and $\varepsilon>\|r(x)\|$. For $i\ge 0$ put $d_i=p(l(v^i x))$. All $\|d_i\|<\varepsilon$. Choose $N>0$ so that $\|l(v^N x)\|\le\varepsilon$ by endpoint decay. Choose lifts
$$
 p(y_i)-q(z_i)=d_i,\qquad
 \max(\|y_i\|,\|z_i\|)\le M\varepsilon,
$$
using the particular choices
$$
 (y_0,z_0)=(0,-r(x)),\qquad (y_N,z_N)=(l(v^N x),0).
$$
Since $p(l(u))d_{i+1}=d_i$, the pairs
$$
 (l(u)y_{i+1}-y_i,\ r(u)z_{i+1}-z_i)
$$
glue to $a_i\in A$. Their norms are bounded by $K\varepsilon$ with $K=(1+\|u\|_A)M$. Telescoping separately on both sides gives
$$
                 x=\sum_{i=0}^{N-1}u^i a_i .
$$
The bound is independent of $N$. Given any integer $m$, choose $\varepsilon$ so that $K\varepsilon\le |\pi|^m$. Then $\|r(x)\|<\varepsilon$ implies $x\in\pi^m A_0[u]$ for the unit ball $A_0$ of $A$. These are the neighborhoods defining the rational topology on $A$ for this chart, whose denominator is $1$. Conversely $\pi^m A_0[u]$ maps into the closed ball of radius $|\pi|^m$ in $C$. This proves equality of the topologies, and completeness and density prove the claimed identification. It is compatible with restriction by density of $A$.

The lifting, density and telescoping statements are `bounded_difference`, `Cut.dense_right` and `Cut.chart_bound` in [ThirtyNextChart.lean](../../LocalPerfectoid/ThirtyNextChart.lean). The last theorem even allows the global norm to be bounded above by the maximum of the side norms.

## 3. Cofinality and the associated graded ring

Let $x$ now denote the outer point. The charts $U_t$ for rational $t\uparrow b$ are cofinal among rational neighborhoods of $x$. To check this for inequalities $|f_j|\le |h|\ne0$ with $f_j,h\in A$, use that $h^2$ is a scalar Laurent series. Near the irrational endpoint $b$ its unique leading monomial dominates the remaining terms strictly and uniformly, so $h$ becomes invertible. If $|f_j(x)|<|h(x)|$ then $(f_j/h)^2$ has norm less than one on a sufficiently short annulus. In the equality case the leading Laurent degrees and coefficient valuations agree by irrationality. Thus for some $c\in k^\times$ we have
$$
                  \|(f_j/h)^2-c^2\|_{[t,b]}<1 .
$$
Indeed use the ratio of the leading residue coefficients for $c$. The element $c^2$ is a scalar graph element of $A$ with inverse of norm one. Hence its value is one throughout $\operatorname{Spa}(A,A^\circ)$. A topologically nilpotent difference has value strictly below one at every continuous valuation on the chart. These checks give the desired inequalities even at points of higher rank. They avoid any assumption that every power-bounded element of a chart belongs to its chosen plus ring.

It follows that the stalk $S$ is the increasing union of the $A_{[t,b]}(0)$, viewed inside the restricted algebra of infinitesimals at $b$ by componentwise injectivity. In particular all products $\epsilon_J$ for finite sets $J$ survive. Write $\kappa$ for the image of the empty component $S\to R_b(0)$. This image is a field, as any germ with nonzero empty component becomes invertible by the preceding leading monomial argument applied to its square. Its kernel $\mathfrak m$ is the maximal ideal. Each of its elements has square zero.

On any one chart the finite free coordinates form a set $P=\{i:s_i<t\}$. The algebra is a polynomial algebra on $\epsilon_i$ for $i\in P$ with $\epsilon_i^2=0$, over the subalgebra omitting those coordinates. The latter injects into the scalar ring. Thus if a germ has every component of cardinality below $d$ zero, then its free terms of degree below $d$ vanish. It belongs to the $d$-th power of the ideal generated by the free variables on that chart. Conversely a product of $d$ elements with zero empty component has no component of cardinality less than $d$. Therefore
$$
 \mathfrak m=(\epsilon_1,\epsilon_2,\ldots),\qquad
 \mathfrak m^d=\{z\in S:z_J=0\text{ whenever }|J|<d\}.
$$
For each $d$, a class modulo the next power is a finite sum of degree $d$ squarefree monomials with coefficients in $\kappa$. Independence follows by taking the degree $d$ components at $b$. We obtain a canonical graded isomorphism
$$
     \operatorname{gr}_{\mathfrak m}(S)
       \cong \kappa[X_1,X_2,\ldots]/(X_i^2:i\ge 1).
$$
In particular the proposed stalk has dimension zero, is separated for the $\mathfrak m$-adic topology, and has an infinite-dimensional cotangent space. Its maximal ideal is nil but has nonzero powers of every order. This calculation uses no choice of a coefficient field inside $S$.
