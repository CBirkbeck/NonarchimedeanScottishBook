# Problem 20 over integral perfectoid rings

**Theorem.** Let $R$ be an integral perfectoid ring at $p$. For every integral
$R$-algebra $S$ satisfying Swan's square and cube condition, the ordinary
$p$-adic completion of $S$ is integral perfectoid. In fact Frobenius on
$S/pS$ is already surjective. There are no finiteness, flatness, separation
or torsion hypotheses on $S$.

The [two final statements](../LocalPerfectoid/Questions/Q20/Integral.lean)
are `problem20_integral` and `problem20_integral_swan`. The second applies
to the [actual seminormalization](../LocalPerfectoid/Questions/Q20/SwanObject.lean)
of any integral algebra, in particular any finite algebra. The first uses
that Swan's condition implies reducedness. If $b^2=0$, apply the condition
to $(0,b)$ to get $b=z^3$ with $z^2=0$.

The topology matters. This theorem uses powers of the ideal $(p)$ over
an **integral** perfectoid base. The [rank-two example](Problem20Double.md)
uses the module topology over a **Tate** base. In particular inverting $p$
before taking a module completion would change the problem.

## Descending one root

Write $j:S\hookrightarrow D$ for an embedding into a reduced ring.
Suppose $x\in D$, $x^p\in j(S)$ and $p^n x\in j(S)$ for some $n$.
Then $x\in j(S)$. Indeed $S[x]$ is finite. Two geometric points over the
same point of $S$ agree on $x$ by division away from $p$ and uniqueness
of a $p$-th root in characteristic $p$. All residue fields of $R$ are
[perfect](../LocalPerfectoid/Questions/Q20/ContentResidue.lean), and
integrality gives algebraic extensions on residue fields. Hence the
common geometric value lies in the residue field itself.
[Geometric descent](../LocalPerfectoid/Questions/Q20/Geometric.lean)
for Swan rings now applies. The [Lean proof](../LocalPerfectoid/Questions/Q20/IntegralSwan.lean)
also allows any denominator dividing a power of $p$.

## The torsion-free calculation

First suppose $p$ is regular in both rings. Choose $\pi,\rho\in R$ with
$\pi^p$ associated to $p$ and $\rho^p=\pi$, using the compatible
[perfectoid parameters](../LocalPerfectoid/Questions/Q20/Kummer.lean).
Use the same letters for their images. Set

$$
 A=R[1/\pi],\qquad B=S[1/\pi],\qquad L=\overline{A^\circ}^{\,B},
$$

where the bar denotes **integral closure**. The relative Frobenius
criterion makes $A$ a complete perfectoid Tate ring with
$\pi A^\circ\subseteq R$. The algebra $B$ is integral over $A$ and
localization preserves Swan's condition. The [Tate theorem](../LocalPerfectoid/Questions/Q20/SwanGeneral.lean)
and [precompletion criterion](../LocalPerfectoid/Questions/Q20/CompletionCriterion.lean)
give surjectivity of Frobenius on $L/pL$.

The key estimate is $S\subseteq L$ and **$\pi L\subseteq S$**. The first
inclusion follows by integrality over $R$. For $y\in L$ choose finitely
many generators of $A^\circ[y]$ as an $A^\circ$-module. A common power
$\pi^N$ carries the generators into $S$. Since $\pi A^\circ\subseteq R$,
we get $\pi^{N+1}y^m\in S$ for every $m$. Thus all sufficiently large
powers of $\pi y$ lie in $S$. Descending the exponent using squares and
cubes gives $\pi y\in S$. Equality of the two reconstructions in $B$
uses reducedness. The bound $N$ can depend on $y$.

For $a\in S$ choose $y\in L$ with $a-y^p\in pL\subseteq\pi S$.
Now $y^p\in S$ and $\pi y\in S$, so the preceding descent gives
$y\in S$. This proves surjectivity modulo $\pi$. To pass from precision
$\pi^i$ to $\pi^{i+1}$ for $i<p$, write the error as $\pi^i c$ and
take $b^p\equiv c\pmod\pi$. Add $\rho^i b$ to the approximate root.
All mixed terms vanish modulo $\pi^p$. For injectivity, if
$a^p\in\pi^p S$ then $(a/\pi)^p\in S$, so descent gives $a/\pi\in S$.
Thus $S/\pi\to S/\pi^p$ is bijective. The relative Frobenius criterion
for completion proves the result because the $\pi$-adic and $p$-adic
filtrations are cofinal.

If only $S$ is $p$-torsion-free, replace $R$ by its quotient by
$\pi$-power torsion. This quotient is integral perfectoid by Tau Ceti's
torsion theorem, the structure map factors through it, and integrality
persists.

## Recovering the vertical part

Now let $J=\ker(S\to S[1/p])$, $T=S/J$ and $B=S[1/p]$.
Reducedness gives $pJ=0$. We need a stronger
[root lifting statement](../LocalPerfectoid/Questions/Q20/IntegralTorsion.lean).
If $x\in B$ and $x^p$ is the image of a specified $a\in S$, then $x$
lifts to $z\in S$ satisfying $z^p=a$ **in $S$**. Use the embedding

$$
 S\longrightarrow B\times\prod_{\mathfrak q\ni p}\kappa(\mathfrak q).
$$

It is injective because all primes are detected. Adjoin to $x$ the
unique roots of $a$ in the displayed perfect residue fields. A power of
$p$ clears its generic denominator and one more factor kills all the
vertical coordinates. Descending this tuple gives $z$.

In particular $T$ satisfies Swan's condition. Given a square and cube
pair in $T$, solve it in $B$. Every power with exponent at least two
of the solution belongs to $T$, hence its $p$-th power does. The lifting
statement brings the solution back to $T$. Thus $\widehat T$ is integral
perfectoid by the torsion-free calculation. Evaluation modulo $p$ gives
surjectivity of Frobenius on $T/pT$. For $a\in S$ write
$a-b^p-pc\in J$. Apply the lifting statement to the generic root zero
of this difference to obtain $z^p=a-b^p-pc$. Then $(b+z)^p\equiv a$
modulo $pS$, including at $p=2$.

## Comparing completions

For a ring $U$ write $r(U)=\sqrt{pU}$. The preceding result makes
$S/r(S)$ perfect. Also $r(S)\to r(T)$ is onto. Indeed, if $x^{p^n}$
is divisible by $p$ in $T$, choose a parameter $v$ from $R$ with
$v^{p^n}$ associated to $p$. Iterated relative Frobenius on $\widehat T$
gives divisibility by $v$ there. Evaluation modulo $p$ reflects this
divisibility in $T$ since $v\mid p$. Lift the cofactor and multiply
by $v$. This [radical lifting argument](../LocalPerfectoid/Questions/Q20/IntegralRadical.lean)
works for any quotient with integral perfectoid completion.

By the integral perfectoid pullback theorem the ring

$$
 P=\widehat T\times_{\widehat T/r(\widehat T)} S/r(S)
$$

is integral perfectoid. The [comparison](../LocalPerfectoid/Questions/Q20/IntegralGlue.lean)
identifies it with $\widehat S$. To see surjectivity modulo $pP$, lift
the second component to $s\in S$. Approximate the first component of
the remaining difference modulo $p^2$ by $t\in T$. Its image is in the
radical, so $t\in r(T)$ by evaluation modulo $p$. Lift $t$ into $r(S)$.
The error now lies in $(p^2\widehat T,0)\subseteq pP$. The extra factor
of $p$ ensures that the quotient still agrees on the overlap.

Conversely if the image of $s$ lies in $p^nP$ for $n>0$, then
$s\in r(S)$ and its class in $T$ is divisible by $p^n$, by evaluation
modulo $p^n$. Subtracting $p^n$ times a lift leaves an element of
$J\cap r(S)=0$ by reducedness. Thus divisibility is reflected at every
level. Successive approximation and separatedness prove the claimed
isomorphism without assuming $S$ itself separated.
