# Problem 20. Almost roots, tame ramification and wild quadratics

## An integral statement

Let $S$ be an integral perfectoid ring. Choose $t_i$ with $t_{i+1}^p=t_i$ and $p=\epsilon t_0$ for a unit $\epsilon$. The choice and Frobenius surjectivity modulo $p$ are supplied by `data_of_integral`. For every $f\in S$, $e\ge0$ and $q=p^k$, $k>0$, there exists $h\in S$ with
$$
      h^q\equiv t_e f\pmod p,\qquad f\mid h^{q+1}.
$$
This is [Fourier.Deep.sharp](../LocalPerfectoid/Questions/Q20/Sharp.lean). It allows $p$-torsion, including $p=2$. The second assertion concerns the ordinary principal ideal in $S$. The exponent $q+1$ permits division with a strict margin at a ramification point.

## The Fourier estimate

Use the [cyclotomic construction](Problem20Fourier.md), now targeting a primitive $q$-th root $\xi$. Write $H_s=\mu_{p^s}$ and $a_s=v(\xi_s-1)$ for any primitive root of order $p^s$, with $v(p)=1$. The seed at level $k$ is
$$
 P(z)=\frac{\xi-1}{p^k}\,z\prod_{y\in H_k\setminus\{1,\xi\}}(z-y).
$$
It takes exactly the values of $\delta_\xi-\delta_1$ on $H_k$. At each higher level $s$ multiply by the normalized product over the complement of a balanced fraction $1/q$ of the primitive roots. The initial margin is $a_k-a_{k+1}=1/q$. To see why this margin survives, put $\alpha=1-1/q$. At level $s\ge k$ the bound for $z$ primitive of level $l>s$ is
$$
 v(P_s(z))\ge -k+a_k-\alpha(s-k)+a_l(\alpha p^s-1).
$$
At $l=s+1$ the improved estimate on the omitted balanced set supplies exactly the missing terms, leaving $a_k-a_{s+1}$. The other new roots are zeros of the factor. At $\xi$ the factor is congruent to one with the same precision. See [DeepSeed](../LocalPerfectoid/Questions/Q20/DeepSeed.lean).

Start the $j$-th subsequent block far enough out that the increase of slope absorbs the initial cost and a valuation margin $j$. The shift $z\mapsto z^{p^{k+j}}$ fixes the old values on $H_{k+j}$ after multiplying by the normalized factor. The slope is
$$
  1-p^{-k}+p^{-(2k+1)}-p^{-(2k+1+j)}.
$$
The [resulting arrays](../LocalPerfectoid/Questions/Q20/DeepApprox.lean) on $H_{N_j}$ converge uniformly coefficientwise after extension by zero and approximate the prescribed two delta functions with valuation at least $1/q$. Every Fourier coefficient has valuation at least $\beta N_j-k$, where $\beta=1/q-1/(p q^2)$. Thus
$$
    (q+1)\beta-1=\frac{(p-1)q-1}{p q^2}>0.
$$
After multiplication of $q+1$ independently twisted Fourier transforms, inversion costs $N_j$. The resulting folded product tends to zero uniformly, also for $p=q=2$.

## Descent and lifting

The [trace projections](Problem20Integral.md) now allow any prescribed denominator $t_r$. Each of the two towers spends at most $t_{r+1}$, using the weight at level $r+1+n+1$ in the step from $n$ to $n+1$. The two losses fit inside $t_r$ since $p\ge2$. These projections agree on earlier stages. See [trace_formula_at](../LocalPerfectoid/Questions/Q20/UniformApprox.lean).

Write $t_e f=x^q+pz$, take $r=e+k$ and use the unit $1+t_e f$. On every split component the delta difference gives a $q$-th root of this unit minus one, hence is congruent to $x$ modulo $t_k$ in the integral closure. The same holds for the Fourier sum by the initial margin. Multiply the projection by $t_r$ to obtain integral weights. Over $S[1/p]$ this yields sums $A_j$ congruent to $t_r x$ modulo $t_k$ in the integral closure. The [carry identity](../LocalPerfectoid/Questions/Q20/Carries.lean) gives explicit integral quotients $B_j$ with
$$
     A_j^{q+1}-f B_j\longrightarrow 0 .
$$
Both sequences are Cauchy by uniform coefficientwise convergence and the integral bounds on the carries.

Pass to sufficiently rapid subsequences. Lift $t_r A_j$ and $t_r^{q+1}B_j$ by summing their increments in $S$. One factor $t_r$ absorbs the initial integral denominators. The first limit $H$ can be chosen so $p\mid(H-t_r^2 x)^q$. The lifted relation is $p(H^{q+1}-f B)=0$. Since $S$ is reduced, every $t_r$ kills the same error. Consequently $h=t_r H$ has $f\mid h^{q+1}$ and $h^q\equiv t_e^4 f\bmod p$. This [lifting argument](../LocalPerfectoid/Questions/Q20/DeepLimit.lean) never needs the principal ideal to be closed. Finally apply this result with $e+2$ and $f$ multiplied by $t_{e+2}^{p^2-4}$ to obtain the assertion above.

## The ramified case

Let $A$ be a complete Hausdorff perfectoid Tate ring with $p$ invertible, and $B$ an integral Swan-seminormal $A$-algebra. Put $S=A^\circ$ and $T$ equal to its integral closure in $B$. Swan's square-cube condition passes to $T$ by integrality of the square root. Suppose $b\in T$ satisfies $b^m=f\in S$ with $(m,p)=1$. We suppress the structural map in the notation.

Choose $i>0$ and $s$ with $ms=1+ip$, and take $l$ large enough that $p^l\ge2i$. Set $q=p^{l+1}$ and $a=p^ls$. Thus $ap=qs$ and $ma\ge i(q+2)$. Choose $h$ from the integral theorem. Then
$$
    (h^a)^{q+1}=(h^{q+1})^a\in b^{i(q+2)}T .
$$
The [seminormal division lemma](../LocalPerfectoid/Questions/Q20/SwanDivision.lean) says that $u^d=v^{d+1}c$ with $d>0$ gives $vy=u$ and $y^d=vc$. For every sufficiently large $n$ one has $v^{n+1}\mid u^n$. Choose a quotient of $u^n$ by $v^n$ in $vT$. It kills the annihilator of $v$, which characterizes it uniquely among solutions in a reduced ring. Descend by the square-cube condition while retaining that annihilator property. This proves the lemma even on components where $v=0$.

Apply the lemma with $u=h^a,v=b^i,d=q+1$. For the resulting $y$, put $E=t_e^s b-y^p$. Then $p\mid b^{ip}E$ by the congruence for $h$, and $b\mid E^{q+1}$ because $b\mid y^{q+1}$. Thus
$$
              p\mid E^N,\qquad N=(q+1)ip+1.
$$
All these exponents are independent of $b$. Choose $n=N+1$ and $e=n+s$. Since $p^N\ge N$, integral closedness in $B$ gives $t_N\mid E$. Also $t_e^s\mid t_n$ and $t_n^p=t_N$, so $t_e^s t_n\mid E$. Now $t_e^s=(t_{e+1}^s)^p$ and $t_{e+1}^s$ is invertible in $B$. Divide $y$ by it using integral closedness once more. We have obtained a $p$-th root of $b$ modulo $t_n$.

For a fixed $m$ the same precision works for any finite sum of such elements. If these sums fill $T$, successive correction gives surjectivity of Frobenius modulo $p$ on $T$. [Tame.perfectoid_sum](../LocalPerfectoid/Questions/Q20/TameSum.lean) proves perfectoidness of the separated uniform completion.

## Consequences in Lean

* [Tame.perfectoid_cyclic](../LocalPerfectoid/Questions/Q20/TameAction.lean) assumes $A\hookrightarrow B$, an $A$-endomorphism $g$ with $g^m=1$ and fixed ring $A$, and $\zeta\in S$ with $\zeta^m=1$ and $\zeta^j-1$ a unit in $S$ for $0<j<m$. For $x\in T$ sum the $m$ Fourier projections of $x/m$. They lie in $T$ and their $m$-th powers are fixed, hence in $S$ by integrality. There is no étaleness hypothesis at the fixed locus.
* At odd primes the involution case needs no roots of unity beyond $-1$. More generally, if each integral element satisfies some monic quadratic equation over $S$, completing the square gives the two required summands. This is `Tame.perfectoid_quadratic`.

The argument gives no general decomposition of an arbitrary integral Swan extension into such sums. The condition that $p$ is invertible is used when dividing out a small root in $B$.

## Quadratic equations at two

Let $p=2$ be invertible in the complete Hausdorff perfectoid Tate ring $A$. Write $S=A^\circ$ and let $T$ be its integral closure in the integral Swan-seminormal $A$-algebra $B$. We suppress the map $S\to T$ in equations. It can have a kernel. We show that every $b\in T$ with $b^2=s b+c$, $s,c\in S$, is a square modulo $t_7$ in $T$. The precision is independent of the coefficients and of $B$.

Put $x=2b-s$ and $f=s^2+4c$, so $x^2=f$. The integral estimate gives $h,z\in S$ such that
$$
 h^4\equiv t_9 f\pmod 2,\qquad h^5=fz.
$$
By Swan division applied to $(h^3)^5=x^6 z^3$, take $\delta\in T$ with $x\delta=h^3$ and $\delta^5=xz^3$. Then $\delta^2=hz$. Indeed $w=\delta^2-hz$ satisfies $x^2w=0$, hence $xw=0$ by reducedness. The fifth-power equations give $\delta w=hw=0$, hence $w^2=0$. This argument also works when $x$ is a zero divisor.

Set $G=hz$, $\lambda=t_{10}^3$ and $E=G^2-t_9^3 f$. Since $fG=h^6$, we have $2\mid f^2 E$. Since $f\mid G^5$, also $f\mid E^5$. Thus $2\mid E^{11}$. Now $(G-\lambda s)^2\equiv E\bmod 2$, so $2\mid(G-\lambda s)^{22}$. Raising the exponent to $32$ and using integral closedness gives $t_5\mid G-\lambda s$ in $T$.

Take $L=t_1\cdots t_9$ and $v=\epsilon t_9$, so $Lv=2$ and $2\mid L^2$. The iterative approximation `Kummer.Data.approx` gives $a,C\in S$ with $G=a^2+L^2C$. Whenever $X^2=A_0^2+L^2 C_0$, division by $L$ in the ambient ring gives an integral element $Y=(X-A_0)/L$, since $Y^2+v A_0Y=C_0$. Applying this first to $\delta$ in $B$ and then to $h^3$ in $A$ gives
$$
 \delta=a+Ly,\qquad y^2+vay=C,\qquad LW=h^3+s a
$$
with $y\in T$ and $W\in S$. For the last assertion use $h^6=(-s a)^2+L^2(s^2C+v^2 cG)$.

Put $u=v^2\lambda$ and $Z=ub+vay$. Expanding and using $LW=(2b-s)(a+Ly)+sa$ gives
$$
 Z^2-(us-v^2a^2)Z=u^2c+(va)^2C+uvaW.
$$
The trace coefficient is divisible by $t_5$ since $a^2\equiv G\equiv\lambda s\bmod t_5$. Thus $Z^2$ agrees with a base element modulo $t_5$. Take two successive square roots of that element modulo $2$ in $S$. If the last root is $r$, then $t_5\mid(Z-r^2)^2$, whence $t_6\mid Z-r^2$ in $T$. Since $ub=Z-C+y^2$, it too is a square modulo $t_6$. Finally $u=(\epsilon t_{11}^7)^2$ and $u t_7\mid t_6$. Integral closedness lets us divide the approximating root by $\epsilon t_{11}^7$ and obtain the asserted square modulo $t_7$.

[Wild.quadratic](../LocalPerfectoid/Questions/Q20/WildQuadratic.lean) proves this uniform estimate. When every element of $T$ has such an equation, successive correction gives Frobenius surjectivity modulo $2$. Combining with the odd-prime result gives [Wild.perfectoid_quadratic and Wild.perfectoid_involution](../LocalPerfectoid/Questions/Q20/WildCompletion.lean) for every prime invertible in $A$. For an involution with fixed ring $A\subseteq B$, the sum and product of an integral element and its conjugate are integral in $A$ and therefore lie in $S$. No splitting hypothesis is used.

## Wild cyclic actions

Let $A$ be a complete Hausdorff perfectoid Tate ring, $p$ invertible in $A$, $S=A^\circ$. Suppose
$$
 \zeta\in S,\qquad \zeta^p=1,\qquad (\zeta-1)^{p-1}\sim p
$$
where the last relation means equality up to a unit of $S$. Let $A\hookrightarrow B$ be integral with $B$ Swan-seminormal, and let $g$ be an $A$-endomorphism with $g^p=1$ and $B^g=A$. Then the separated uniform completion of $B$ is perfectoid. This is [Wild.perfectoid_cyclic](../LocalPerfectoid/Questions/Q20/WildCyclic.lean). Write $T$ for the integral closure of $S$ in $B$. It is Swan-seminormal, integrally closed in $B$, and $T^g=S$. There is no freeness assumption at the ramification locus.

### An auxiliary reduced ring

Write $t_i$ for the compatible roots in the first section. Form
$$
 J=\{(x_n)\in T^{\mathbf N}\mid p\mid x_n\text{ for all sufficiently large }n\},
 \qquad R=T^{\mathbf N}/\sqrt J.
$$
A sequence represents zero exactly when some single $t_e$ divides all sufficiently late terms. Indeed $t_e^{p^e}$ is associated to $p$. If a fixed power $x_n^d$ is eventually divisible by $p$, choose $p^e\ge d$ and apply integral closedness to $x_n/t_e$.

The class $\tau$ of $(t_n)$ has a useful property. If $\tau x$ is a $p$-th power in $R$, so is $x$. For representatives, suppose $t_n x_n-y_n^p$ is eventually divisible by $t_e$. For $n\ge e+1$ we have $t_nt_{e+1}\mid t_e$. Thus $t_{n+1}\mid y_n$ by integral closedness, and $y_n/t_{n+1}$ works modulo $t_{e+1}$. This gives [Tail.unscale](../LocalPerfectoid/Questions/Q20/Tail.lean). If Frobenius is onto on $R$, every $x\in T$ has a root modulo a fixed $t_e$ independent of $x$. Otherwise take $x_n$ with no root modulo $t_n$ and apply surjectivity to this sequence. Successive correction now gives Frobenius surjectivity modulo $p$ on $T$.

The induced action on $R$ has perfect invariants. If $x$ is fixed, the termwise orbit product of a representative is a sequence in $S$ representing $x^p$. Take two successive roots modulo $p$ in $S$. Injectivity of Frobenius on $R$ gives a fixed root of $x$.

### Lowering the order of a difference

Put $\Delta=g-1$ on $R$. Then $\Delta^p=0$ and $\Delta^{p-1}=\sum_{i=0}^{p-1}g^i$. If $\Delta c=a$ is invariant, then $\Delta^m(c^m)=m!a^m$.

We will find a fixed $u$ with the same division property as $\tau$ and show that for every such $c$ and $1\le m<p$ there exist $z,w\in R$ with $\Delta z,w$ fixed and
$$
 w(\Delta z)^{pm}=u a.
$$
This suffices by induction on $\Delta^{m+1}x=0$. The case $m=0$ is perfectness of the invariants. Otherwise take $c=\Delta^{m-1}x$. Choose $b$ fixed with $b^p=w/m!$. Applying $\Delta^m$ to $ux-(bz^m)^p$ gives zero. The induction hypothesis makes $ux$ a $p$-th power, and division gives the conclusion. See [Orbit.surjective](../LocalPerfectoid/Questions/Q20/OrbitSurjective.lean).

### Constructing the correction

Put $L_n=t_1\cdots t_n$, so $p=\epsilon L_n^{p-1}t_n$. By integral closedness in $A$, $\zeta-1=L_n r_n$ with $r_n\in S$ and $r_n^{p-1}\sim t_n$. Write $r$ for the class of $(r_n)$ in $R$. We use $u=(r^p\tau^2)^p$. Since $r\mid\tau$, multiplying an equation $ux=y^p$ by a suitable $p$-th power reduces division by $u$ to repeated division by $\tau$.

Lift $c^{p-1}$ to a sequence $X_n$ and put
$$
 F_n=\sum_{i=0}^{p-1}\zeta^i g^i X_n .
$$
Then $\zeta g F_n=F_n$, so $F_n^p\in S$. In $R$ we have $\zeta=1$ by reducedness. Thus $F=(p-1)!a^{p-1}$ there by the trace identity.

Fix $\ell=p^3$, $q=\ell p$. At index $n$ apply the sharp estimate to obtain $h,s\in S$ satisfying
$$
 h^q\equiv t_n F_n^p\bmod p,\qquad h^{q+1}=F_n^p s .
$$
By [Swan division](../LocalPerfectoid/Questions/Q20/WildRoot.lean) there is $d\in T$ such that
$$
 F_nd=h^{\ell+1},\qquad d^p=h^{p-1}s,\qquad \operatorname{Ann}(F_n)d=0.
$$
Indeed $(h^{\ell+1})^{q+1}=F_n^{q+2}F_n^{p-2}s^{\ell+1}$. The last condition follows from the resulting power equation, and allows cancellation in the other identities even on components where $F_n$ vanishes. It gives $gd=\zeta d$.

Since $d^p\in S$, choose $b,C\in S$ with $d^p=b^p+L_n^p C$. Then $z_n=(d-b)/L_n$ lies in $T$. Expanding the equation gives a monic polynomial for $z_n$ because $L_n^{p-1}\mid p$. We have $gz_n-z_n=r_n d$. Thus $\Delta z=rd$ is invariant in $R$, writing $d$ also for the class of the sequence. In $R$,
$$
 (d^p)^\ell=\tau^{\ell+1} F^p.
$$
Multiplication by $F^q$ gives equality using $Fd=h^{\ell+1}$ and $h^q=\tau F^p$. Both sides annihilate $\operatorname{Ann}(F)$ since $h\mid d^p$, so reducedness gives the equality.

Consequently $((\Delta z)^p)^\ell=(r^p)^\ell\tau^{\ell+1}((p-1)!a^{p-1})^p$. Its $m$-th power divides $(u a)^\ell$ in the invariant ring. In fact $m\le p$, $m(\ell+1)\le 2p\ell$ and $mp(p-1)\le\ell$. Taking an invariant $\ell$-th root of the explicit multiplier yields the required $w$. See [Orbit.weight](../LocalPerfectoid/Questions/Q20/OrbitWeight.lean) and [Tail.perfect](../LocalPerfectoid/Questions/Q20/TailEnd.lean).

## Removing the cyclotomic hypothesis

[PrimeAction.lean](../LocalPerfectoid/Questions/Q20/PrimeAction.lean) proves the following. Let $A$ be a complete Hausdorff perfectoid Tate ring with $p$ invertible. Let $A\hookrightarrow B$ be an integral extension with $B$ Swan-seminormal and let $g$ be an $A$-endomorphism of $B$ with $g^p=1$ under composition and $B^g=A$. The uniform completion of $B$ is perfectoid. There is no freeness condition on the action or choice of roots of unity in $A$. Even before completion Frobenius is surjective modulo $p$ on the integral closure $T$ of $S=A^\circ$ in $B$.

**Ascent of Swan seminormality.** [SwanAscent.lean](../LocalPerfectoid/Questions/Q20/SwanAscent.lean) treats an injective integral map $C\to D$ with finite family of $C$-endomorphisms $\sigma_i$ including $\sigma_e=1$. Assume $\sum_i \sigma_i(x)$ is scalar for each $x$, and there are finite families $u_j,v_j$ with
$$
\sum_j u_j\sigma_i(v_j)=\delta_{ie}.
$$
If $C$ is Swan-seminormal then so is $D$. Indeed, for nilpotent $x$, the traces of $v_jx$ vanish by reducedness of $C$, so the identity gives $x=0$. Embed $D$ into the integral closure of $C$ in the product of the residue fields at all primes of $D$. For $a^3=b^2$ solve $y_i^2=\sigma_i(a)$, $y_i^3=\sigma_i(b)$ in this overring by taking the ratio on the nonzero locus and zero elsewhere.

The sums $\sum_i\sigma_i(v)y_i$ are scalar by integral descent. To see the fibre condition at a prime of $C$, strip the initial coefficients in that prime from a monic equation for $a$. On the reduced fibre the equation reads $a^m(s+aQ(a))=0$ with $s$ outside the prime. Multiplying by the corresponding $y_i$ after applying $\sigma_i$ and using reducedness gives $s y_i=-\sigma_i(bQ(a))$ there. Thus $s$ times each sum is scalar. Descent and the displayed identity recover $y_e$ in $D$.

Apply this to $D=C[X]/\Phi_p$ for $p$ invertible, with $\zeta$ the image of $X$ and twists $\zeta\mapsto\zeta^i$ for $1\le i<p$. Geometric sums give scalar traces, and dual pairs are $p^{-1}\zeta^{(p-1)j},\zeta^j$ for $0\le j<p$. In particular $B[\zeta]$ is Swan-seminormal, where adjoining $\zeta$ here always means this entire cyclotomic factor.

**The base lattice.** Let $L$ be the integral closure of $S$ in $A[\zeta]$. Every $y\in L$ lifts integrally through $A[X]/(X^p-1)$. Write $y=(\zeta-1)P(\zeta)$ using invertibility of $\zeta-1$. For a monic annihilator $f$ of $y$, the lift $z=(X-1)P(X)$ satisfies $(X-1)f(z)=0$ and hence $zf(z)=0$. The full Kummer theorem gives surjectivity of Frobenius modulo $p$ on $L$. [EtaleLattice.lean](../LocalPerfectoid/Questions/Q20/EtaleLattice.lean) promotes this to integral perfectoidness using completeness for the finite topology and root closedness of the integral lattice. The binomial equation gives $(\zeta-1)^{p-1}=-p(1+(\zeta-1)c)$ in $L$. The second factor is a unit since $\zeta-1$ lies in the Jacobson radical.

**Return to the original extension.** Extend $g$ coefficientwise to $B[\zeta]$. Uniqueness of the power basis expansion identifies the fixed ring with $A[\zeta]$, and injectivity detects integrality on this subring. The wild cyclic theorem above now applies on the integral lattice in $B[\zeta]$. For $x\in T$ and $y^p\equiv x\bmod p$ upstairs, take the negative sum of the $p-1$ cyclotomic conjugates of $y$. This lies in $T$, with $p$-th power congruent to $-(p-1)x\equiv x$ upstairs. Division by $p$ in $B$ and detection of integrality show the congruence holds in $T$. This works also at $p=2$.
