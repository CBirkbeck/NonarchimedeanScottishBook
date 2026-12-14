# Problem 35. Two discs glued at increasingly many points

**Theorem.** There exists a complete Hausdorff uniform Tate ring $A$ for which no morphism of Huber pairs

$$
  f\colon (A,A^\circ)\longrightarrow (B,B^+)
$$

to a stably uniform Tate ring induces both a bijection on adic spectra and isomorphisms on all completed residue fields.

This gives a negative answer to [Problem 35 of the Nonarchimedean Scottish Book](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_35), since a homeomorphism would in particular give a bijection. The theorem is `LocalPerfectoid.ScottishBook.problem35` in `LocalPerfectoid/Questions/Q35/Problem35.lean`. The definition `NoStableReplacement` allows arbitrary target universes and imposes no completeness assumption on $B$. A continuous unital map from a Tate ring to any Huber ring sends a topologically nilpotent unit to a topologically nilpotent unit, so the Tate hypothesis on the target is automatic. The isomorphisms in `ResidueIsos` are topological field isomorphisms compatible with the maps of the source ring into the completed residue fields.

The obstruction occurs on one rational subdomain. We construct a sequence of elements that become power-bounded there. If the target were stably uniform, we could clear their denominators modulo one coordinate using a single exponent. We detect the failure of this bound by comparing values at the origins of two discs. The main estimate is a Schwarz inequality derived from approximation in individual residue fields.

## 1. The ring and its test elements

Let $K$ be an algebraically closed nonarchimedean normed field and choose $\pi\in K$ with $0<\rho=|\pi|<1$. We will take $K=\mathbf{C}_3$ and $\pi=3$. For each $i\geq 0$ choose a set $S_i\subset K$ of size $m_i=2(i+1)$ such that

$$
 |a|=\rho \quad(a\in S_i),\qquad
 |a-b|=\rho \quad(a,b\in S_i,\ a\ne b).
$$

To construct such sets, first build finite sets of units at pairwise distance one. Given such a set $E$, choose a root of $X\prod_{e\in E}(X-e)=1$. Its norm cannot exceed one, since then all factors would have norm greater than one. Thus every factor has norm at most one, and the product forces equality for each factor. Adjoin this root and repeat. Scaling by $\pi$ gives the desired sets (`GluedDisc.unitPoints` and `GluedDisc.Data.ofAlgClosed` in `GluedDiscPoints.lean`).

Let $D$ be the set of real-valued multiplicative nonarchimedean seminorms $v$ on $K[T]$ extending $|\cdot|$ with $v(T)\leq 1$. Give it the topology of pointwise convergence. Write $[a]$ for evaluation at $a$ followed by $|\cdot|$, whenever $|a|\leq 1$.

Form the ring $L$ of families $(P_i,Q_i)_{i\geq 0}$ of pairs of polynomials in $K[T]$ subject to

$$
 P_i(a)=Q_i(a)\quad(a\in S_i),\qquad
 v(P_i),v(Q_i)\leq 1\quad(v\in D).
$$

Write $u$ for the diagonal scalar $\pi$ and $w$ for the diagonal variable $T$. Put $R=L[1/u]$, with neighbourhood basis $u^nL$ at zero, and $A=\widehat R$. Inverting $u$ gives one common denominator for the entire family. The coordinate maps $\ell_i,r_i\colon R\to K[T]$ still agree after evaluation at every point of $S_i$.

The open subring $L$ is bounded, so $L\subseteq R^\circ$. If $z\in R^\circ$, there is an $n$ such that $u^nz^j\in L$ for all $j\geq 0$. For $\alpha=\ell_i$ or $r_i$, we get $\rho^n v(\alpha z)^j\leq 1$ for all $j$, hence $v(\alpha z)\leq 1$. This proves $L=R^\circ$ and uniformity. The unit Gauss norm separates nonzero polynomials, so $\bigcap_n u^nL=0$. The completion is a complete Hausdorff uniform Tate ring, with $A^\circ$ the closure of $R^\circ$. See `GluedDiscRing.lean`, `GluedDisc.Data.mem_L_iff` in `GluedDiscUniform.lean` and the completion instances used in `problem35_of_discs`.

Put $F_i(T)=\prod_{a\in S_i}(T-a)$. Let $x_i\in L$ be supported at index $i$ with pair $(0,F_i)$ there. Define $z_i=u^{-(i+1)}x_i$. Since $x_i^2=x_iF_i(w)$ and $m_i=2(i+1)$, we have

$$
 z_i^2=x_i\prod_{a\in S_i}\left(\frac wu-\frac a\pi\right),
 \qquad
 |(\ell_i z_i)(0)-(r_i z_i)(0)|=\rho^{i+1}.
 \tag{1}
$$

These are the calculations in `GluedDiscWitness.lean`, including `GluedDisc.Data.z_sq` and `GluedDisc.Data.eval_gap`.

## 2. A bound forced by stable uniformity

Suppose a morphism $f$ as in the theorem exists. Write $g\colon R\to B$ for its restriction and $U=g(u)$, $W=g(w)$. The element $U$ is a topologically nilpotent unit. Consider the completed rational localisation $C=B\langle W/U\rangle$ with numerators $U,W$ and denominator $U$. In $C$, the element $W/U$ is power-bounded, as are the images of $x_i$ and the constants $a/\pi$ in (1). Thus the image of $z_i^2$ is power-bounded, hence so is that of $z_i$. This is `GluedDisc.Data.z_powerBounded`.

Fix a ring of definition $B_0$ from a pair of definition of $B$. Stable uniformity makes $C^\circ$ bounded. Consequently a single $N\geq 0$ puts $U^N C^\circ$ inside the ring of definition of $C$ obtained from $B_0[W/U]$. Here the algebraic localisation at $U$ identifies with $B$ because $U$ is a unit. The inverse image in this localisation of the completed ring of definition is exactly $B_0[W/U]$. Indeed this is an open, hence closed, additive subgroup in the localisation topology, and the completed ring of definition is its closure in the completion. This inverse image argument also works if the localisation topology is nonseparated.

The subring $B^\circ+WB$ contains $B_0$ and $W/U$, so for every $z\in R$ with power-bounded image in $C$ we have

$$
 g(u^Nz)=b+Wx,\qquad b\in B^\circ,\quad x\in B.
 \tag{2}
$$

The pullback uses `PairOfDefinition.coe_mem_completionRingOfDefinition_iff` in the proof of `common_bound` in `Obstruction.lean`. The last subring is `Branch.mod_coordinate` in `ConcreteObstructionEnd.lean`. We will show that, for every $i$, (2) implies

$$
 \rho^N |(\ell_i z)(0)-(r_i z)(0)|\leq \rho^{m_i}.
 \tag{3}
$$

## 3. Lifting real seminorms and approximating by fractions

Call a real-valued multiplicative nonarchimedean seminorm **integral** if it is at most one on power-bounded elements. Such a seminorm $v$ on $R$ is uniformly continuous whenever it takes a unit $t$ to a value less than one. Indeed the open sets $t^nR^\circ$ give the required small values at zero, and $|v(c)-v(d)|\leq v(c-d)$. The same argument works in any Tate ring.

We need the following two consequences of the hypotheses on $f$, formalised as `RankPreserving` in `ConcreteObstructionRank.lean`.

1. Each integral $v$ on $R$ with $0<v(u)<1$ has a unique integral extension $\lambda$ to $B$ along $g$, with $\lambda(g(a))=v(a)$ for all $a\in R$.
2. Given any integral $\lambda$ on $B$ with $0<\lambda(U)<1$, any $b\in B$ and any $\delta>0$, there exist $a,c\in R$ with

   $$
     \lambda(b\,g(c)-g(a))<\delta\,\lambda(g(c)).
     \tag{4}
   $$

First prove the assertions for $A$ and $f$. If $y\in\operatorname{Spa}(B,B^+)$ lies over $x$, the fractions from $A/\operatorname{supp}(x)$ are dense in the completed residue field at $y$ by the assumed isomorphism. For every $d\in B$ of nonzero value we can therefore find $a,c\in A$ with

$$
 |b f(c)-f(a)|_y < |d f(c)|_y.
$$

This uses the open valuation ball of radius $|d|_y$ around the image of $b$ and holds for valuations of arbitrary rank (`ResidueIsos.approx` in `ResidueApprox.lean`).

For the first assertion, $v$ on $A$ defines an adic point $x$ by continuity and integrality. Let $y$ be the unique point over it. For $|b|_y\ne 0$ take $d=b$ in the last inequality. The ultrametric inequality gives $|b|_y=|f(a)|_y/|f(c)|_y$. Assign $\lambda(b)=v(a)/v(c)$, and assign zero on the support of $y$. Cross multiplication shows that the correspondence preserves and reflects order, since the restriction of $y$ represents $x$. It respects products by multiplying representatives. Thus it gives a real seminorm representing $y$ and extending $v$. For each $b\in B^\circ$ some $U^k$ places all powers of $b$ in the open plus ring $B^+$. Hence $\lambda(U)^k\lambda(b)^j\leq 1$ for every $j$, proving integrality. Any other integral extension defines a point over $x$ and so represents $y$ as well. The same fractions determine all its values. For the second assertion, apply the density inequality at the point defined by $\lambda$, taking $d=U^n$ with $\lambda(U)^n<\delta$. See `RealLift.extension` in `ResidueReal.lean` and `rankPreserving_of_residueIsos` in `RankTransfer.lean`.

Finally an integral $v$ on $R$ as above extends uniquely to $A$ by uniform continuity, and its extension is integral since $A^\circ$ is the closure of $R^\circ$. Uniqueness of lifts descends by continuity. The strict inequality (4) defines an open condition on the pair $(a,c)$ in $A^2$, so density permits both entries to be taken in $R$. This is `RankPreserving.of_completion` in `RankCompletion.lean`.

## 4. Comparing the two discs

Fix $i$ and abbreviate $\ell=\ell_i$, $r=r_i$, $S=S_i$, $m=m_i$, $\varepsilon=\rho^m$. For each $\alpha\in\{\ell,r\}$ and $v\in D$, the seminorm $v\circ\alpha$ is integral by the description of $R^\circ$ and takes $u$ to $\rho$. Denote its unique lift to $B$ by $\lambda^\alpha_v$.

These lifts vary continuously in $v$ for the pointwise topology. Indeed $D$ is compact Hausdorff, since its defining conditions are closed and the values on each polynomial are bounded by the maximum of its coefficient norms. Likewise the integral seminorms on $B$ taking $U$ to $\rho$ form a compact Hausdorff space. For each $b\in B$, choose $n$ with $U^nb\in B^\circ$, giving the bound $\lambda(b)\leq\rho^{-n}$. In both cases compactness follows from compactness of products of closed bounded intervals. The graph of the lift is closed by the equations $\lambda(g(a))=v(\alpha a)$ for $a\in R$. Projection of the graph onto $D$ is a continuous bijection from a compact space to a Hausdorff space and hence a homeomorphism (`compact_disc`, `compact_target` and `exists_lift` in `ConcreteObstructionLift.lean`).

Take $b\in B^\circ$ from (2). At $v$, choose a pair $(a_\alpha,c_\alpha)$ as in (4) for each $\lambda^\alpha_v$ with precision $\delta=\varepsilon$. Write $p_\alpha=\alpha(a_\alpha)$ and $q_\alpha=\alpha(c_\alpha)$. In the fraction field of $K[T]/\ker v$, the two fractions $p_\alpha/q_\alpha$ are defined because (4) forces nonzero denominators. Each has norm at most one by (4) and $\lambda^\alpha_v(b)\leq 1$. Define

$$
 h(v)=\max\left\{\varepsilon,
   \frac{v(p_\ell q_r-p_r q_\ell)}{v(q_\ell q_r)}
   \right\}.
 \tag{5}
$$

For a fixed side $\alpha$, any two choices give fractions differing by less than $\varepsilon$ in this field. Indeed the corresponding fractions in the residue field of $\lambda^\alpha_v$ are both within $\varepsilon$ of $b$. Clearing denominators and using the restriction equation transfers the inequality to $v$. Thus changing either choice leaves (5) unchanged by the ultrametric inequality. In particular this argument never requires subtracting elements from two different completed residue fields.

By continuity of the lifts, the same choices satisfy (4) on an open neighbourhood of $v$. We have constructed a continuous function $h\colon D\to[\varepsilon,1]$, locally given by $\max\{\varepsilon,v(P)/v(Q)\}$ for polynomials $P,Q$ with $v(Q)>0$. Compactness supplies a finite subcover of such neighbourhoods. Let $F$ be the finite set of all roots of their denominators. See `FractionPair.clip`, `Lift.compare` and `Branch.profile` in `ConcreteObstructionApprox.lean`.

At $[a]$ for $a\in S$, the two coordinate maps give identical evaluations on $R$, so uniqueness gives identical lifts. We can choose the same approximating pair on both sides, giving $h([a])=\varepsilon$. At $[0]$ both lifts kill $W$, so (2) permits the choice $(u^Nz,1)$ on each side. Consequently

$$
 h([0])=\max\{\varepsilon,\rho^N |(\ell z)(0)-(r z)(0)|\}.
$$

These specialisations are `Branch.profile_agree`, `Branch.near_origin` and `Branch.estimate` in `ConcreteObstructionEnd.lean`. To prove (3) it remains to establish $h([0])\leq\varepsilon$.

## 5. A Schwarz inequality on the disc

We now use only the properties of $h$ proved above. For $|a|\leq 1$ and $0\leq t\leq 1$, let $v_{a,t}$ be the Gauss seminorm of radius $t$ in the variable $T-a$, taking $v_{a,0}=[a]$. Put $H(a,t)=h(v_{a,t})$. For each nonzero polynomial $P$, factorisation gives

$$
 v_{a,t}(P)=|\operatorname{lc}(P)|
 \prod_{\beta\text{ root of }P}\max\{t,|a-\beta|\},
 \tag{6}
$$

with multiplicities. This proves continuity along each radius and $v_{a,t}=v_{b,t}$ when $|a-b|\leq t$. The Gauss seminorms exist for every real radius, including radii outside the value group (`exists_discGauss` in `GluedDiscGauss.lean` and `Paths.path_polynomial` in `ConcreteObstructionPaths.lean`).

**Local exponents.** Suppose $H(a,t)>\varepsilon$ and $0<t<1$. Choose one local description $h(v)=v(P)/v(Q)$ near $v_{a,t}$, which is possible by continuity since the value exceeds the cutoff. Define $k$ to be the number of roots of $P$ minus the number of roots of $Q$ in $|X-a|\leq t$. For $|b-a|\leq t$, define $k_b$ in the same way using $|X-b|<t$. For $s$ sufficiently close to $t$, formula (6) gives

$$
 \begin{aligned}
 H(a,s)&=H(a,t)(s/t)^k &&(s>t),\\
 H(b,s)&=H(a,t)(s/t)^{k_b} &&(s<t).
 \end{aligned}
 \tag{7}
$$

Indeed for each fixed centre in (6), roots at distance exactly $t$ from that centre contribute a varying factor only when the radius increases. Closeness on the inner side may depend on $b$. When $t=0$ and $H(a,0)>\varepsilon$, the local numerator and denominator are nonzero at $a$, so (6) gives constancy for small positive radii. These facts are `Paths.has_slopes`.

The closed ball $|X-a|\leq t$ is partitioned into open balls $|X-b|<t$, which we call its inward directions. The exponent $k_b$ depends only on this direction. Summing the inward exponents over distinct directions gives $k$, since only finitely many contain roots. In particular, if each direction containing a root of $Q$ has nonnegative exponent, then $k$ is at least the sum over any chosen distinct directions. This is the counting inequality `Paths.count_out` in `ConcreteObstructionCount.lean`.

**Monotonicity.** Fix $a$ and $0\leq T_0\leq 1$. Maximise $H(b,t)$ for $0\leq t\leq T_0$ on the finitely many paths with centres

$$
 b\in(\{a\}\cup F)\cap\{x:|x-a|\leq T_0\}.
$$

Choose a maximiser with the largest radius. If the maximum exceeded $H(a,T_0)$, it would exceed $\varepsilon$, and its radius would be less than $T_0$ because all these paths agree at $T_0$. Local constancy at zero excludes radius zero. At the maximiser, each direction containing a denominator root can be tested using that root as centre, since the root lies in the displayed finite set. Its inward exponent must be nonnegative by (7), as a negative exponent would increase the value on moving to a smaller radius. Thus $k\geq 0$. Moving to a slightly larger radius on the same path now gives at least the maximum, contradicting the choice of largest radius. This proves $H(a,s)\leq H(a,T_0)$ for $0\leq s\leq T_0$ (`Paths.Slopes.mono`). In particular, all inward exponents in (7) are nonnegative.

**Marked directions.** If $c\in S$ and $H(c,t)>\varepsilon$, then $H(c,s)<H(c,t)$ for every $0\leq s<t$. Indeed let $t_0$ be the first radius in $[0,t]$ attaining $H(c,t)$. It exists by continuity and is positive since $H(c,0)=\varepsilon$. If $t_0<t$, the inward exponent towards $c$ at $t_0$ is positive by (7) and the strict inequality at earlier radii. All other inward exponents are nonnegative, so the outward exponent is positive. This forces values just after $t_0$ to exceed $H(c,t)$, contradicting monotonicity (`Paths.Slopes.strict`). Thus whenever (7) applies at a disc containing $c$, the inward exponent in the direction of $c$ is at least one.

**The estimate.** Suppose $H(0,0)>\varepsilon=\rho^m$. Choose the largest radius $t$ maximising

$$
 J(s)=\frac{H(0,s)}{s^m}\qquad (\rho\leq s\leq 1).
$$

By monotonicity $J(\rho)>1$, whereas $J(1)\leq 1$. Hence $t<1$ and $H(0,t)>\varepsilon$. We claim that the outward exponent $k$ at $t$ satisfies $k\geq m$.

* If $t=\rho$, the $m$ marked centres of $S$ give distinct inward directions because their mutual distances are $\rho$. Each contributes at least one.
* If $t>\rho$, then for $s<t$ sufficiently close to $t$ we have $J(s)\leq J(t)$. By (7) this says $(s/t)^{k_0}\leq(s/t)^m$, so $k_0\geq m$.

In both cases the remaining inward exponents are nonnegative, proving the claim. Formula (7) now gives $J(s)\geq J(t)$ for some $s>t$, contrary to the choice of $t$. We conclude $h([0])\leq\varepsilon$. This is `Paths.Slopes.schwarz_bound` in `ConcreteObstructionMaximum.lean`, applied in `Branch.schwarz` in `ConcreteObstructionSchwarz.lean`.

## 6. Contradiction

Together, (2) and the Schwarz inequality give (3) for one $N$ valid simultaneously for every index $i$ and every $z$ with power-bounded image in $C$ (`Branch.endpoint`). Take $i=N$ and $z=z_N$. By (1) and (3),

$$
  \rho^{2N+1}=\rho^N\rho^{N+1}\leq\rho^{2(N+1)},
$$

which is impossible for $0<\rho<1$. This is `GluedDisc.Data.failure` in `GluedDisc.lean`. The theorem `problem35_of_discs` applies this contradiction to the completed source $(A,A^\circ)$, and `problem35` supplies the field $\mathbf{C}_3$ and the scalar $3$.
