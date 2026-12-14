# Rational localisations and the mixed-characteristic counterexample

For every prime $p$, [MixedGluing.lean](../LocalPerfectoid/Questions/Q02/MixedGluing.lean) proves the following statement over $K=\mathbf C_p$.

There is a complete uniform Tate domain $A$ with an isometric embedding of $K$ whose nonempty spectrum $\operatorname{Spa}(A,A^\circ)$ has a cover indexed by eight rational opens. The restriction to each nonempty member is isomorphic as a pre-adic space to a sheafy, stably uniform affinoid perfectoid model. The ring $A$ is not perfectoid at any prime. For every pair of definition the original structure presheaf fails the sheaf condition. In particular $A$ is neither sheafy nor stably uniform.

This is the uniform case of Scottish Book Problem 2 in mixed characteristic. The result leaves open the mixed-characteristic question with a sheaf or stable uniformity hypothesis on the source. The geometric assertion concerns the rational restrictions of the original presentation. No assertion about the identification of a sheafification is needed.

The proof also establishes that all completed rational localisations of an arbitrary perfectoid Tate ring are perfectoid. The first three sections give that argument, including the treatment of a denominator without prescribed roots. The last section describes how the example and its gluing obstruction use these results.

## 1. A single fraction with compatible roots

Let $A$ now denote an arbitrary perfectoid Tate ring at $p$ and let $R=A^\circ$ be its power-bounded subring. Choose compatible sequences $f_n,g_n\in R$ with
$$
 f_{n+1}^p=f_n,\qquad g_{n+1}^p=g_n,
$$
where at least one of $f_0,g_0$ is a unit of $A$. Work first in $S=A[1/g_0]$ with the rational localisation topology for $f_0/g_0$. There is no separatedness assumption on $S$. Write $x_n=f_n/g_n$ in $S$, suppressing the structure maps. Define
$$
 D=\bigcup_{n\geq 0} R[x_n]\ \subset S.
$$
Here $R[x_n]$ denotes an image ring. The rings are nested because $x_{n+1}^p=x_n$. The subring $D$ is open because it contains $R[x_0]$. For $i=mp^n+r$ with $0\leq r<p^n$,
$$
 g_0 x_n^i=g_n^{p^n-r} f_n^r x_0^m .
$$
Consequently $g_0D\subset R[x_0]$. The latter is bounded, by boundedness of the image of $R$ and of the powers of $x_0$. Since $g_0$ is a unit of $S$, this bounds $D$ simultaneously at all levels. See [FractionBounds.lean](../LocalPerfectoid/Shared/FractionBounds.lean).

### Clearing relations

Suppose $f,g\in R$ with one of them a unit of $A$. If $e\in R[X]$ vanishes at $f/g$ in $A[1/g]$, then
$$
 f e,\ g e \ \in (gX-f)R[X].
$$
First $e=(gX-f)b$ in $A[X]$, since $g$ becomes a unit in the quotient by $gX-f$ and the map from $A[1/g]$ to the quotient takes $f/g$ to $X$. The integral coefficient estimate works even with zero divisors. Write $b=\sum b_i X^i$, $u_i=g b_i$. Then $f b_0\in R$ and $c_i=u_i-fb_{i+1}\in R$. The finite $R$-module spanned by $1$ and the $u_i$ is closed under multiplication, by induction on the first index in
$$
 u_0u_j=c_j u_0+f b_0 u_{j+1},\qquad
 u_{i+1}u_j=c_j u_{i+1}+u_i u_{j+1}-c_i u_{j+1}.
$$
Each $u_i$ is therefore integral over $R$, hence belongs to $R$. The same follows for $f b_i$. This proves the estimate in [GaussRelation.lean](../LocalPerfectoid/Shared/GaussRelation.lean).

Choose a pseudouniformiser $w\in R$ with $w^{4p}\mid p$ in $R$. One can use the second compatible root of a pseudouniformiser $\pi$ with $\pi^p\mid p$. If $f_0$ is a unit in $A$, then $f_0\mid w^m$ in $R$ for some $m$ by topological nilpotence. For large $n$, $f_n^{p^n}=f_0$ divides $(w^p)^{p^n}$. Since $w^p/f_n$ lies in $A$ and its $p^n$-th power belongs to $R$, we have $f_n\mid w^p$ in $R$. The same argument applies if $g_0$ is a unit. For all sufficiently large $n$ the estimate gives
$$
 e(x_n)=0\quad\Longrightarrow\quad w^p e\in (g_nX-f_n)R[X].
$$
The level threshold is independent of $e$.

### The estimate on inverse Frobenius

We claim that
$$
 a\in D,\quad a^p\in w^{2p}D\quad\Longrightarrow\quad a\in wD. \tag{1}
$$
Choose a common sufficiently high level so that $a=E(x_n)$ and $a^p=w^{2p}H(x_n)$ with $E,H\in R[X]$. Clearing relations gives
$$
 w^p(E^p-w^{2p}H)=(g_nX-f_n)C,\qquad C\in R[X].
$$
Frobenius induces an isomorphism $R/(w^2)\to R/(w^{2p})$. Surjectivity follows from Frobenius surjectivity modulo $p$. Injectivity follows since $(a/w^2)^p\in R$ implies $a/w^2\in R$. Compose reduction modulo $w^{2p}$ with its inverse and then with the map into $D/(w^2)$. The resulting ring map sends $r^p$ to the class of $r$. Extend it to polynomials by sending $X$ to the class of $x_{n+1}$. The right side vanishes since $g_{n+1}x_{n+1}=f_{n+1}$, and the left side gives $wE(x_n)$ modulo $w^2$. Multiplication by $w$ is injective in $D$ because $w$ is a unit in $S$. This proves (1). See [RootPolynomial.lean](../LocalPerfectoid/Shared/RootPolynomial.lean) and [FractionStep.lean](../LocalPerfectoid/Shared/FractionStep.lean).

For power-bounded $z\in S$, choose $N$ with $w^Nz^j\in D$ for all $j\geq 0$. If $N>3$, then $pN\geq 2p+N$ and
$$
 (w^N z^j)^p=w^{pN-N}(w^Nz^{pj})\in w^{2p}D.
$$
By (1) we can decrease $N$ by one. Thus $w^3 S^\circ\subset D$, proving uniformity of $S$. Frobenius is surjective on $D/pD$ by moving one level up for $x_n$ and taking roots of the coefficients modulo $p$. Applied to $w^{3p}z\in D$ this gives $b\in D$ with $w^{3p}z-b^p\in w^{4p}D$. Hence
$$
 z-(b/w^3)^p\in w^pD .
$$
The quotient $b/w^3$ is power-bounded since its $p$-th power is. Density extends the approximation to the separated completion. Its power-bounded elements can be approximated modulo $w^p$ in the unit ball by elements of $S^\circ$, since power-boundedness of elements of $S$ is detected in the completion. This gives the perfectoid criterion in [AlmostStep.lean](../LocalPerfectoid/Shared/AlmostStep.lean).

## 2. From a single fraction to arbitrary rational data

Call an element a sharp if it admits a compatible sequence of $p$-power roots. The Lean predicate `Good` also permits multiplication by a unit whose two directions are power-bounded. For a single fraction of such elements, simultaneous scaling by a large power of $\pi$ makes both sequences integral. The ratio changes by a power-bounded unit with power-bounded inverse, so the same universal bounds apply.

For a finite list of these fractions with common denominator $g$, first impose the single fraction $\pi^k/g$ with $k$ large enough that this is power-bounded on the given completed localisation. Such a $k$ exists because $g$ is invertible there. Now $g$ is a unit, so the other fractions can be imposed one at a time. At each step the map to the given completed localisation extends by the universal property. At the end the prescribed bounds also give a map from the given localisation into the tower. Their composite on the given localisation is the identity, by uniqueness. A continuous retract of a perfectoid Tate ring is perfectoid in this setting. Indeed both maps preserve power-bounded elements, so boundedness and the Frobenius approximation pass to the retract. See [SingleFraction.lean](../LocalPerfectoid/Shared/SingleFraction.lean), [ManyFractions.lean](../LocalPerfectoid/Shared/ManyFractions.lean) and [PerfectoidRetract.lean](../LocalPerfectoid/Shared/PerfectoidRetract.lean).

### A sharp approximation that works before uniformity

Fix an integral sharp pseudouniformiser $\pi$ with $\pi^p\mid p$. The central estimate in [SharpApproximation.lean](../LocalPerfectoid/Shared/SharpApproximation.lean) has the following form. Given $a\in A$ and $k\geq 0$, we can choose a sharp $a'$ such that for every continuous homomorphism $\rho:A\to B$ to a Tate ring and every unit $b\in B$,
$$
 \frac{\rho(a)}b,\ \frac{\rho(\pi^k)}b\in B^\circ
 \quad\Longrightarrow\quad
 \frac{\rho(a-a')}{\rho(\pi)b}\in B^\circ. \tag{2}
$$
The statement of `Step.approximate` asks for `Good` and the proof supplies the compatible roots explicitly. The bound tests power-boundedness directly, so it applies to a target whose uniformity has yet to be established.

First suppose $a\in R$. For $m\geq0$ define $W_m$ as the ideal of $R$ generated by the integral sharps $z$ satisfying
$$
 \frac{\rho(z)}b\in B^\circ
 \quad\text{whenever}\quad
 \frac{\rho(a)}b,\ \frac{\rho(\pi^m)}b\in B^\circ .
$$
Every element of $W_m$ satisfies the same bound. We have $W_0=R$ and $\pi^m\in W_m$. Also $\pi W_m\subset W_{m+1}$, by testing a generator against $b/\rho(\pi)$ and using that its product with $\pi$ is again sharp.

Every $u\in W_m$ can be written
$$
 u=z+p v,\qquad z\text{ an integral sharp},\quad v\in W_m. \tag{3}
$$
For multiplication by a coefficient in $R$, approximate the coefficient by a sharp modulo $p$, which is possible by surjectivity of sharp modulo $p$. For addition, take two sharps $x,y\in W_m$ with compatible roots $x_i,y_i$. If $z$ is the sharp of their sum in the tilt, then
$$
 z\equiv (x_m+y_m)^{p^m}\pmod {p^{m+1}R}.
$$
This follows from additivity on the $m$-th coordinates modulo $p$, followed by $m$ successive $p$-th powers. Each mixed binomial coefficient is divisible by $p$. For $N=p^m$ the mixed monomial $v_i=x_m^i y_m^{N-i}$ is sharp and satisfies the defining bound of $W_m$ because
$$
 \left(\frac{\rho(v_i)}b\right)^N=
 \left(\frac{\rho(x)}b\right)^i
 \left(\frac{\rho(y)}b\right)^{N-i}.
$$
The remaining error lies in $pW_m$ since $p^m\in W_m$. Thus $x+y-z\in pW_m$, proving (3) by induction over the ideal span.

Now $a\in W_m$ for all $m$. Starting from $W_0=R$, write $a=z+pv$ by (3). Since $pv\in\pi W_m\subset W_{m+1}$ and $a$ satisfies the defining bound for $W_{m+1}$, the sharp $z$ satisfies it too. It is therefore a generator of $W_{m+1}$. Applying (3) at $m=k$ proves (2) because $\pi\mid p$. For arbitrary $a$, apply the integral case to $\pi^n a$ at level $n+k$, then divide the sharp by $\pi^n$ and use the test unit $\rho(\pi)^n b$.

## 3. Changing the chart

In a complete separated Tate target, the estimate (2) is symmetric in $a$ and $a'$. Suppress $\rho$. Suppose $a'/b$ and $\pi^k/b$ are power-bounded. For sufficiently large $n$, so is $\pi^n a/b$. If $n>0$, apply (2) with denominator $b/\pi^n$. It gives power-boundedness of $\pi^{n-1}(a-a')/b$, hence also of $\pi^{n-1}a/b$. Descend to $n=0$ and use (2) once more.

Choose $k$ as above for a chart with arbitrary denominator $g$ and numerators $f_i$. Approximate all of them with this same $k$ and form the new chart with denominator $g'$ and numerators $f_i',\pi^k$. On the original chart, (2) shows that $g'/g$ differs from $1$ by a topologically nilpotent element. Its inverse is power-bounded by the geometric series. The bounds for $f_i'/g'$ and $\pi^k/g'$ follow. Symmetry yields the reverse comparison. The same retraction argument now proves perfectoidness of the original chart. This proves stable uniformity, as the numerators of a rational chart in a Tate ring generate the unit ideal whenever their ideal is open.

The relevant Lean results are in [ChangeBound.lean](../LocalPerfectoid/Shared/ChangeBound.lean), [ChangeChart.lean](../LocalPerfectoid/Shared/ChangeChart.lean) and [PerfectoidStable.lean](../LocalPerfectoid/Shared/PerfectoidStable.lean). They impose no common coefficient field and no hypothesis on a chosen presentation of a completed rational localisation.

## 4. The mixed-characteristic sparse ring and the incompatible global quotient

Return to $K=\mathbf C_p$. The [sparse monoid](../LocalPerfectoid/Shared/Sparse.lean) is the one described in the [characteristic-$p$ proof](../PROOF.md). Write $G=\mathbf Z[1/p]$. Choose $w\in K$ with $|p|<|w|^2<1$ and compatible $p$-power roots $\lambda_i$ of $\lambda_0=w^2$. In a Gauss algebra on a coordinate $P$ with all exponents in $G$, put
$$
 Q_r=\lim_{n\to\infty}(\lambda_{n+r}-P^{1/p^{n+r}})^{p^n},
 \qquad Q=Q_0.
$$
Successive terms differ by an element of norm at most $|p|^{n+1}$. Thus $Q_{r+1}^p=Q_r$ and $\|P+Q-w^2\|\leq |p|$. In particular $P+Q=w^2u$ with $\|u-1\|<1$. This correction permits both $P$ and $Q$ to have compatible roots. In the ambient Gauss field they have norm one.

Add independent Gauss coordinates $X,Y,Z$. Form the closed $K$-linear span $A$ of
$$
 P^m Q^n X^iY^j Z^d,\qquad
 (m,i,d),(n,j,d)\in M,
$$
where $M$ is the sparse monoid. The norm is multiplicative. The degree-zero part has the exponents $m\geq |i|$, $n\geq |j|$, and contains both $u$ and $u^{-1}$. In describing the cover one may replace $P,Q$ by $P/u,Q/u$ to get an exact sum of $w^2$. Since $u$ and its inverse are power-bounded this preserves the valuation inequalities.

* The two inner $P$ charts have $|w|^2\leq |P|\leq |w|$ and $|PX^\sigma|\leq |P|$, for $\sigma=\pm1$. The two inner $Q$ charts interchange $P,X$ with $Q,Y$.
* The four outer charts have $|P|,|Q|\geq |w|$ and $|PQX^\sigma|,|PQY^\tau|\leq |PQ|$ with the two signs independent.

These inequalities cover all ranks by the ultrametric inequality and the product identities for opposite signs. On each inner chart all positive-degree monomials vanish by the sparse shift estimate. For example on an inner $P$ chart any such monomial has image divisible by $P^N$ with a uniformly bounded quotient for every $N$. Here $P$ is topologically nilpotent, so this image is zero. The chart map factors through the degree-zero comparison algebra.

On an outer chart the map factors through the comparison algebra allowing all grid exponents in positive degree while retaining the same degree-zero part. The shift argument bounds the map after combining terms at each fixed $(i,j,d)$, which accounts for all cancellations among powers of $P,Q$. The two comparison algebras are perfectoid by taking roots modulo $p$ in their coefficient blocks. For the degree-zero blocks the coefficient disc uses nonnegative powers of $P$ and contains every nonnegative grid power of $Q$ by the limit formula. These arguments appear in [MixedInner](../LocalPerfectoid/Shared/MixedInner.lean), [MixedOuter](../LocalPerfectoid/Shared/MixedOuter.lean) and [MixedBase](../LocalPerfectoid/Shared/MixedBase.lean). The chart is a continuous retract of the corresponding rational localisation of its comparison algebra. The coordinates here satisfy the compatible-root condition up to integral units, so [MixedCharts](../LocalPerfectoid/Shared/MixedCharts.lean) already uses the finite-fraction theorem from Section 2. General rational stability from Section 3 supplies sheafiness and stable uniformity of the chart models.

The element $\zeta=Z^{1/p}$ in the ambient field is at distance at least one from every finite sum defining $A$. Indeed in a term contributing to $(i,j,d)=(0,0,1/p)$ the sparse gap gives $m,n\geq 1$. Evaluation at $P=0$ kills its coefficient, whereas the coefficient of $\zeta$ evaluates to $1$. Coefficient projection and evaluation are contractive. Thus $\zeta\notin A$. An integral $p$-th root of $Z$ modulo $p$ would be at distance strictly less than one from $\zeta$ by the binomial estimate. This rules out perfectoidness at $p$. No other prime is topologically nilpotent.

For the failure of sheafiness, the sparse pole-clearing lemma gives $N$ such that
$$
 d_0=(PQ)^N,\qquad a=d_0\zeta\in A .
$$
Since $d_0\ne0$, we have $d_0\nmid a$ in $A$. On the outer charts $d_0$ is invertible and on the inner charts $a$ is zero. Choose $a/d_0$ on each outer chart and $0$ on each inner chart. On every intersection touching an outer chart, both sections solve $d_0s=a$ and the coefficient $d_0$ is invertible there. On inner–inner intersections the two sections are both zero. If the structure presheaf were a sheaf they would glue to a global section $s$, and uniqueness would give $d_0s=a$. The original ring is complete, so its global sections on this presentation are $A$. This contradicts nondivisibility. Stable uniformity is excluded by the sheaf theorem for stably uniform Tate rings.

## Lean entry points

All names below lie in `LocalPerfectoid.ScottishBook`.

| Theorem | Statement |
| --- | --- |
| `Step.approximate` | Relative approximation (2) |
| `Step.rational` and `Step.stable` | Rational perfectoidness and stable uniformity of every perfectoid Tate ring |
| `problem2_mixed_obstruction` and `problem2_obstruction_C2` | The uniform counterexample over $\mathbf C_p$ and its closed instance at $p=2$ |
| `problem28_stable_Cp` and `problem28_stable_C2` | A nonflat completed rational localisation over $\mathbf C_p$ with both rings stably uniform, sheafy and perfectoid |

[MixedSpace.lean](../LocalPerfectoid/Shared/MixedSpace.lean) uses the isomorphism between a rational restriction and the spectrum of its completed localisation with the completed integral subring. The field embedding into the chart model is the composite through $A$. [MixedGluing.lean](../LocalPerfectoid/Questions/Q02/MixedGluing.lean) proves the local-to-global divisibility lemma for the actual presentation presheaf and applies it to $a,d_0$.
