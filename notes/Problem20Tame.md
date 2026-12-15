# Problem 20. Tame ramification and almost roots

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
